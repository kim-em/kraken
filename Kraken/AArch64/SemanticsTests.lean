module

import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Semantics
meta import Kraken.AArch64.Semantics

open Kraken (Labels)
open Kraken.AArch64

/-! `interp!` and `B_cond` resolve labels through the `Labels` instance. -/

@[instance_reducible] private def known : Labels := ⟨fun l => if l == "known" then some 16 else none⟩

#guard (letI := known; ConstExpr.interp! (.add (.label "known") (.int64 4)) ⟨0, 5⟩) == 20

#guard match (letI := known
    Operation.interp (w := .W64) (.B_cond .EQ (.label "known")) ⟨0, 4⟩
      { status := { n := false, z := true, c := false, v := false } }
      (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
  | .done st => st.pc == 16
  | _ => false

/-! `interp!` reads symbol modifiers from the `SymbolResolver` instance, and the relocation
operators take the page, the low 12 bits, or bits [23:12] of their values. -/

/-- A GOT slot for `foo` at `0x1008`, and `tv` at `0x123456` from the thread pointer. -/
@[instance_reducible] private def linked : SymbolResolver where
  symbol? | .got, "foo" => some 0x1008 | .tprel, "tv" => some 0x123456 | _, _ => none

#guard (letI := known; letI := linked; ConstExpr.interp! (.pg_hi21 (.sym .got "foo")) ⟨0, 4⟩) == 0x1000
#guard (letI := known; letI := linked; ConstExpr.interp! (.lo12 (.sym .got "foo")) ⟨0, 4⟩) == 0x8
#guard (letI := known; letI := linked; ConstExpr.interp! (.hi12 (.sym .tprel "tv")) ⟨0, 4⟩) == 0x123
#guard (letI := known; letI := linked; ConstExpr.interp! (.lo12 (.sym .tprel "tv")) ⟨0, 4⟩) == 0x456

/-- Run `ops` from `data` in an executable whose linker resolves symbols as `linked` does. -/
private def runLinked (ops : List (Operation .W64)) (data : MachineData) : Option MachineData :=
  let prog := .label "main" :: ops.map (fun op => .instr ⟨.W64, op⟩)
  let exe : Executable := { Program.fakeLayout prog with resolve? := fun | .sym m l => linked.symbol? m l | _ => none }
  letI := exe.labels
  let start := Kraken.label! "main"
  let done (st : MachineState) := st.pc == exe.addrOf prog.length
  ((Executable.eval exe { data, pc := start } done).map (·.data)).toOption

-- `adrp x0, :got:foo; ldr x0, [x0, :got_lo12:foo]` loads the GOT slot of `foo`.
#guard (runLinked [
    .ADRP .X0 (.pg_hi21 (.sym .got "foo")),
    .LDR .X0 (.addr { base := .X0, off := .imm { imm := .lo12 (.sym .got "foo"), index := none } })
  ] { dmem := (List.replicate 8 (0 : UInt8) ++ [0x34, 0x12] ++ List.replicate 6 0).At 0x1000 }).map
    (·.regs.X0) == some 0x1234

-- `add x0, x1, :tprel_hi12:tv, lsl #12; add x0, x0, :tprel_lo12_nc:tv` adds the offset of `tv`.
#guard (runLinked [
    .ADD_e .X0 .X1 (.imm { imm := .hi12 (.sym .tprel "tv"), shift := .S12 }),
    .ADD_e .X0 .X0 (.imm { imm := .lo12 (.sym .tprel "tv"), shift := .S0 })
  ] { regs := { X1 := 0x7000_0000 } }).map (·.regs.X0) == some 0x7012_3456

-- With an addend, both halves are taken of `TPREL(tv) + A`, so a carry into bit 12 reaches the
-- `hi12` half: `0x123456 + 0xbaa = 0x124000`, and `0x123456 - 0x457 = 0x122fff`.
#guard (runLinked [
    .ADD_e .X0 .X1 (.imm { imm := .hi12 (.add (.sym .tprel "tv") (.int64 0xbaa)), shift := .S12 }),
    .ADD_e .X0 .X0 (.imm { imm := .lo12 (.add (.sym .tprel "tv") (.int64 0xbaa)), shift := .S0 }),
    .ADD_e .X2 .X1 (.imm { imm := .hi12 (.sub (.sym .tprel "tv") (.int64 0x457)), shift := .S12 }),
    .ADD_e .X2 .X2 (.imm { imm := .lo12 (.sub (.sym .tprel "tv") (.int64 0x457)), shift := .S0 })
  ] { regs := { X1 := 0x7000_0000 } }).map (fun d => (d.regs.X0, d.regs.X2)) ==
    some (0x7012_4000, 0x7012_2fff)

-- The `blr` of a TLS descriptor call is a `blr`.
#guard match (letI := known
    Operation.interp (w := .W64) (.BLR_tlsdesc "tv" .X1) ⟨0, 4⟩ { regs := { X1 := 0x40 } }
      (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
  | .done st => st.pc == 0x40 && st.data.regs.X30 == 4
  | _ => false

-- Proofs resolve a symbol modifier from a hypothesis about the resolver.
example [Labels] [SymbolResolver] (h : symbol? .tprel "tv" = some 0x123456) (p : Std.Rco Int64) :
    ConstExpr.interp! (.lo12 (.sym .tprel "tv")) p = 0x456 := by
  simp [ConstExpr.interp!, h]

private partial def accessChecks :
    Effects → Option (List (Nat × Nat) × List (Nat × Nat))
  | .done _ => some ([], [])
  | .require_read_access p ok => (accessChecks (ok ())).map fun (rs, ws) => ((p.lower.val, p.upper.val) :: rs, ws)
  | .require_write_access p ok => (accessChecks (ok ())).map fun (rs, ws) => (rs, (p.lower.val, p.upper.val) :: ws)
  | _ => none

private def s : MachineData := { dmem := (List.replicate 64 0).At 0x1000 }

#guard ([MemWidth.W8, .W16, .W32, .W64].all fun w =>
  accessChecks (s.load 0x1000 w fun _ s => .done ⟨s, 0⟩) ==
    some ([(0x1000, 0x1000 + w.bytes)], []) &&
  accessChecks (s.store (w := w) 0x1000 0 fun s => .done ⟨s, 0⟩) ==
    some ([], [(0x1000, 0x1000 + w.bytes)]))

private def wrapping : MachineData :=
  { dmem := (List.replicate 64 0).At 0xfffffffffffffff8 }

#guard accessChecks (wrapping.load 0xfffffffffffffffc .W64 fun _ s => .done ⟨s, 0⟩) ==
  some ([(0xfffffffffffffffc, UInt64.size), (0, 4)], [])
#guard accessChecks (wrapping.store (w := .W64) 0xfffffffffffffffc 0 fun s => .done ⟨s, 0⟩) ==
  some ([], [(0xfffffffffffffffc, UInt64.size), (0, 4)])

#guard match AddrExpr.checkSPAlignment { base := .SP, off := .imm { imm := .int64 0, index := none } }
      { regs := { SP := 0x1008 } } (fun _ => .done ⟨{}, 0⟩) with
  | .unaligned_sp sp => sp == 0x1008#64
  | _ => false

private def runPrfm (ops : List (Operation .W64)) (data : MachineData) : Option MachineData :=
  let prog := .label "main" :: ops.map (fun op => .instr ⟨.W64, op⟩)
  let exe := Program.fakeLayout prog
  letI := exe.labels
  let start := Kraken.label! "main"
  let done (st : MachineState) := st.pc == exe.addrOf prog.length
  ((Executable.eval exe { data, pc := start } done).map (·.data)).toOption

#guard
  let init : MachineData := {
    regs := { X0 := 0, X1 := 0xdeadbeef, SP := 0x100 },
    status := { n := true, z := false, c := true, v := true }
  }
  runPrfm [
    .PRFM .pldl1keep { base := .X0, off := 0 },
    .PRFM .pldl2keep { base := .SP, off := 64 },
    .PRFM .pstl3strm { base := .X1, off := 64 }
  ] init == some init

#guard
  let init : MachineData := {
    regs := { SP := 0x108 },
    status := { n := false, z := true, c := false, v := false }
  }
  runPrfm [
    .PRFM .pldl1keep { base := .SP, off := 0 },
    .PRFM .plil2strm {
      base := .SP,
      off := .reg { reg := ⟨.W64, .X0⟩, ext := { type := .UXTX, amount := .E3 } }
    }
  ] init == some init

/-! Load-acquire, load-acquire RCpc and store-release are plain accesses at `[Xn|SP]`. Loads zero-extend into the whole
`Xt` (a `Wt` destination clears bits 63:32), and the byte and halfword stores store the low bits of `Wt`.
`sp` must be 16-aligned when it is the base. -/

private def runOp {w} (op : Operation w) (s : MachineData) : Effects :=
  letI : Labels := ⟨fun _ => none⟩
  Operation.interp op ⟨0, 4⟩ s (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)

private def ordered : MachineData := {
  regs := { X0 := 0xffffffffffffffff, X1 := 0x1000, X2 := 0x0102030405060708, SP := 0x1000 },
  dmem := [0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff, 0x00].At 0x1000 }

private def loaded (e : Effects) : Option UInt64 :=
  (e.run 0).toOption.map (·.data.regs.X0)

#guard loaded (runOp (.LDAR .X0 ⟨.X1⟩) ordered) == some 0x8877665544332211
#guard loaded (runOp (.LDAR .W0 ⟨.SP⟩) ordered) == some 0x44332211
#guard loaded (runOp (.LDARB .W0 ⟨.X1⟩) ordered) == some 0x11
#guard loaded (runOp (.LDARH .W0 ⟨.SP⟩) ordered) == some 0x2211
#guard loaded (runOp (.LDAPR .X0 ⟨.SP⟩) ordered) == some 0x8877665544332211
#guard loaded (runOp (.LDAPR .W0 ⟨.X1⟩) ordered) == some 0x44332211
#guard loaded (runOp (.LDAPRB .W0 ⟨.SP⟩) ordered) == some 0x11
#guard loaded (runOp (.LDAPRH .W0 ⟨.X1⟩) ordered) == some 0x2211

private def stored (e : Effects) : Option (List UInt8) :=
  (e.run 0).toOption.bind (Mem.loadBytes ·.data.dmem 0x1000 16)

#guard stored (runOp (.STLR .X2 ⟨.X1⟩) ordered) == some
  [0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff, 0x00]
#guard stored (runOp (.STLR .W2 ⟨.SP⟩) ordered) == some
  [0x08, 0x07, 0x06, 0x05, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff, 0x00]
#guard stored (runOp (.STLRB .W2 ⟨.X1⟩) ordered) == some
  [0x08, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff, 0x00]
#guard stored (runOp (.STLRH .WZR ⟨.SP⟩) ordered) == some
  [0x00, 0x00, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff, 0x00]

/-! Each access requires read or write permission for exactly its bytes. -/

#guard accessChecks (runOp (.LDAR .X0 ⟨.X1⟩) ordered) == some ([(0x1000, 0x1008)], [])
#guard accessChecks (runOp (.LDARH .W0 ⟨.X1⟩) ordered) == some ([(0x1000, 0x1002)], [])
#guard accessChecks (runOp (.LDAPRB .W0 ⟨.X1⟩) ordered) == some ([(0x1000, 0x1001)], [])
#guard accessChecks (runOp (.STLR .W2 ⟨.X1⟩) ordered) == some ([], [(0x1000, 0x1004)])
#guard accessChecks (runOp (.STLRB .W2 ⟨.X1⟩) ordered) == some ([], [(0x1000, 0x1001)])

#guard [runOp (.LDAR .X0 ⟨.SP⟩) { ordered with regs.SP := 0x1008 },
    runOp (.LDAPRH .W0 ⟨.SP⟩) { ordered with regs.SP := 0x1004 },
    runOp (.STLRB .W2 ⟨.SP⟩) { ordered with regs.SP := 0x1001 }].all fun
  | .unaligned_sp sp => sp == 0x1008#64 || sp == 0x1004#64 || sp == 0x1001#64
  | _ => false

/-! A load-acquire or store-release at an address that is not a multiple of its size raises an
Alignment fault, before any access. With `sp` as the base, `sp`'s own alignment is checked first. -/

#guard [(runOp (.LDAR .X0 ⟨.X1⟩) { ordered with regs.X1 := 0x1004 }, 0x1004#64, 8),
    (runOp (.LDAR .W0 ⟨.X1⟩) { ordered with regs.X1 := 0x1002 }, 0x1002#64, 4),
    (runOp (.LDAPRH .W0 ⟨.X1⟩) { ordered with regs.X1 := 0x1003 }, 0x1003#64, 2),
    (runOp (.STLR .X2 ⟨.X1⟩) { ordered with regs.X1 := 0x1001 }, 0x1001#64, 8),
    (runOp (.STLRH .W2 ⟨.X1⟩) { ordered with regs.X1 := 0x1005 }, 0x1005#64, 2)].all fun
  | (.alignment_fault addr bytes, addr', bytes') => addr == addr' && bytes == bytes'
  | _ => false

#guard [runOp (.LDAR .W0 ⟨.X1⟩) { ordered with regs.X1 := 0x1004 },
    runOp (.LDARB .W0 ⟨.X1⟩) { ordered with regs.X1 := 0x1003 },
    runOp (.STLRB .W2 ⟨.X1⟩) { ordered with regs.X1 := 0x1007 },
    runOp (.STLRH .W2 ⟨.X1⟩) { ordered with regs.X1 := 0x1006 }].all fun e => (e.run 0).toOption.isSome

#guard match runOp (.LDAR .X0 ⟨.SP⟩) { ordered with regs.SP := 0x1004 } with
  | .unaligned_sp sp => sp == 0x1004#64
  | _ => false

/-! `dmb` changes nothing in the sequential model. -/

#guard
  let s : MachineData := {
    regs := { X0 := 0x1234, SP := 0x1008 },
    status := { n := true, z := false, c := true, v := false },
    dmem := (List.replicate 8 7).At 0x1000 }
  [BarrierOp.OSHLD, .OSHST, .OSH, .NSHLD, .NSHST, .NSH, .ISHLD, .ISHST, .ISH, .LD, .ST, .SY].all fun opt =>
    match (letI : Labels := ⟨fun _ => none⟩
        Operation.interp (w := .W64) (.DMB opt) ⟨0, 4⟩ s (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
    | .done st => st.data == s && st.pc == 4
    | _ => false

/-! `brk` raises a Breakpoint Instruction exception carrying its immediate, and `udf` an Undefined
Instruction exception. -/

#guard match (letI : Labels := ⟨fun _ => none⟩
    Operation.interp (w := .W64) (.BRK 0x3e8) ⟨0, 4⟩ {} (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
  | .breakpoint imm => imm == 0x3e8#16
  | _ => false

#guard match (letI : Labels := ⟨fun _ => none⟩
    Operation.interp (w := .W64) (.UDF 0) ⟨0, 4⟩ {} (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
  | .invalid_opcode => true
  | _ => false

/-! `mrs` reads `TPIDR_EL0` into a 64-bit register, and discards it when the destination is `xzr`. -/

#guard match (letI : Labels := ⟨fun _ => none⟩
    Operation.interp (w := .W64) (.MRS .X3 .TPIDR_EL0) ⟨0, 4⟩ { tpidrEL0 := 0xfedcba9876543210 }
      (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
  | .done st => st.data.regs.X3 == 0xfedcba9876543210
  | _ => false

#guard match (letI : Labels := ⟨fun _ => none⟩
    Operation.interp (w := .W64) (.MRS .XZR .TPIDR_EL0) ⟨0, 4⟩ { tpidrEL0 := 7 }
      (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
  | .done st => st.data == { tpidrEL0 := 7 }
  | _ => false

/-! An atomic memory operation (`ld<op>`, `swp`) loads the old value into `Rt`, zero-extended, and stores
its operation on the old value and the low bits of `Rs`. `xzr` as `Rt` discards the old value. -/

private def rest : List UInt8 := [0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff, 0x00]

#guard [(AtomicOp.ADD, [0x19, 0x29, 0x39, 0x49, 0x59, 0x69, 0x79, 0x89]),
    (.CLR, [0x11, 0x20, 0x31, 0x40, 0x51, 0x64, 0x75, 0x88]),
    (.EOR, [0x19, 0x25, 0x35, 0x41, 0x51, 0x65, 0x75, 0x89]),
    (.SET, [0x19, 0x27, 0x37, 0x45, 0x55, 0x67, 0x77, 0x89]),
    (.SWP, [0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01])].all fun (op, bytes) =>
  let e := runOp (.ATOMIC op .plain .X2 .X0 ⟨.X1⟩) ordered
  loaded e == some 0x8877665544332211 && stored e == some (bytes ++ rest)

#guard
  let e := runOp (.ATOMIC .SET .acquire .W2 .W0 ⟨.SP⟩) ordered
  loaded e == some 0x44332211 && stored e == some ([0x19, 0x27, 0x37, 0x45, 0x55, 0x66, 0x77, 0x88] ++ rest)
#guard
  let e := runOp (.ATOMICB .ADD .release .W2 .W0 ⟨.X1⟩) ordered
  loaded e == some 0x11 && stored e == some ([0x19, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88] ++ rest)
#guard
  let e := runOp (.ATOMICH .EOR .acquireRelease .W2 .W0 ⟨.X1⟩) ordered
  loaded e == some 0x2211 && stored e == some ([0x19, 0x25, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88] ++ rest)
#guard match (runOp (.ATOMIC .SWP .plain .X2 .XZR ⟨.X1⟩) ordered).run 0 with
  | .ok st => st.data.regs == ordered.regs &&
    Mem.loadBytes st.data.dmem 0x1000 16 == some ([0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01] ++ rest)
  | .error _ => false

/-! Compare and swap loads the old value into `Rs`, zero-extended, and stores `Rt` if the old value
equals the low bits of `Rs`. Whether a failed comparison writes the old value back is an unlabelled
choice, and both choices leave the same state. -/

private def matching : MachineData := { ordered with regs.X0 := 0x8877665544332211 }

#guard
  let e := runOp (.CAS .plain .X0 .X2 ⟨.X1⟩) matching
  loaded e == some 0x8877665544332211 &&
    stored e == some ([0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01] ++ rest)
#guard
  let e := runOp (.CAS .acquire .W0 .W2 ⟨.SP⟩) { ordered with regs.X0 := 0x44332211 }
  loaded e == some 0x44332211 && stored e == some ([0x08, 0x07, 0x06, 0x05, 0x55, 0x66, 0x77, 0x88] ++ rest)
#guard
  let e := runOp (.CASB .release .W0 .W2 ⟨.X1⟩) { ordered with regs.X0 := 0xffffff11 }
  loaded e == some 0x11 && stored e == some ([0x08, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88] ++ rest)
#guard
  let e := runOp (.CASH .acquireRelease .W0 .W2 ⟨.X1⟩) { ordered with regs.X0 := 0x2211 }
  loaded e == some 0x2211 && stored e == some ([0x08, 0x07, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88] ++ rest)

/-- The states `e` ends in under each resolution of its unlabelled choices (`writeFailedCAS`'s write is
`false` under hash 0 and `true` under hash 1). -/
private def bothRuns (e : Effects) : List (Option MachineData) :=
  [0, 1].map fun h => (e.run h).toOption.map (·.data)

#guard bothRuns (runOp (.CAS .plain .X0 .X2 ⟨.X1⟩) ordered) == [some matching, some matching]
#guard bothRuns (runOp (.CASH .plain .W0 .W2 ⟨.X1⟩) { ordered with regs.X0 := 0xffff2212 }) ==
  [some { ordered with regs.X0 := 0x2211 }, some { ordered with regs.X0 := 0x2211 }]
#guard !(runOp (.CAS .plain .X0 .X2 ⟨.X1⟩) ordered).deterministic &&
  (runOp (.CAS .plain .X0 .X2 ⟨.X1⟩) matching).deterministic

/-! Compare and swap pair compares the pair at `[Xn|SP]`, the first register at the lower address, with
`Rs` and `R(s+1)`, stores `Rt` and `R(t+1)` if both are equal, and loads the pair into `Rs` and `R(s+1)`. -/

private def pairs : MachineData := { ordered with regs := { ordered.regs with
  X4 := 0x8877665544332211, X5 := 0x00ffeeddccbbaa99, X6 := 0x0102030405060708, X7 := 0x1112131415161718 } }

#guard match (runOp (.CASP .plain .X4 .X5 .X6 .X7 ⟨.X1⟩) pairs).run 0 with
  | .ok st => st.data.regs == pairs.regs && Mem.loadBytes st.data.dmem 0x1000 16 == some
    [0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01, 0x18, 0x17, 0x16, 0x15, 0x14, 0x13, 0x12, 0x11]
  | .error _ => false
#guard match (runOp (.CASP .acquire .W4 .W5 .W6 .W7 ⟨.SP⟩) { pairs with regs.X5 := 0x88776655 }).run 0 with
  | .ok st => st.data.regs.X4 == 0x44332211 && st.data.regs.X5 == 0x88776655 &&
    Mem.loadBytes st.data.dmem 0x1000 16 == some ([0x08, 0x07, 0x06, 0x05, 0x18, 0x17, 0x16, 0x15] ++ rest)
  | .error _ => false
#guard bothRuns (runOp (.CASP .release .X4 .X5 .X6 .X7 ⟨.X1⟩) { pairs with regs.X5 := 0 }) ==
  [some pairs, some pairs]
#guard bothRuns (runOp (.CASP .plain .X4 .X5 .X6 .X7 ⟨.X1⟩) { pairs with regs.X4 := 0 }) ==
  [some pairs, some pairs]
#guard
  let s : MachineData := { pairs with regs.X5 := 0x88776655 }
  let s' : MachineData := { s with regs.X4 := 0x44332211 }
  bothRuns (runOp (.CASP .plain .W4 .W5 .W6 .W7 ⟨.X1⟩) { s with regs.X4 := 0 }) == [some s', some s']

/-- The non-memory load that `e` reaches after its permission requirements. -/
private partial def nonmemLoad : Effects → Option (BitVec 64 × Nat)
  | .require_read_access _ ok | .require_write_access _ ok => nonmemLoad (ok ())
  | .nonmem_load _ addr bits _ => some (addr, bits)
  | _ => none

-- The pair is one access, which reaches beyond memory as a whole.
#guard nonmemLoad (runOp (.CASP .plain .X4 .X5 .X6 .X7 ⟨.X1⟩)
  { pairs with dmem := (List.replicate 8 7).At 0x1000 }) == some (0x1000, 128)

/-! Every atomic access requires read and write permission for all its bytes before it reads, on every
continuation. Then its load requires read permission, and each store that it performs requires write
permission immediately before it: a failed compare and swap writes back only under one of its two
choices. -/

/-- The permission requirements of `e`, in order (`'r'` read, `'w'` write), resolving its unlabelled
choices with `h`. -/
private partial def accessTrace (h : UInt64) : Effects → Option (List (Char × Nat × Nat))
  | .done _ => some []
  | .require_read_access p ok => (('r', p.lower.val, p.upper.val) :: ·) <$> accessTrace h (ok ())
  | .require_write_access p ok => (('w', p.lower.val, p.upper.val) :: ·) <$> accessTrace h (ok ())
  | @Kraken.Effects.undefined _ _ t cont => accessTrace h (cont (t.from_hash h))
  | _ => none

#guard accessTrace 0 (runOp (.ATOMIC .ADD .plain .X2 .X0 ⟨.X1⟩) ordered) ==
  some [('r', 0x1000, 0x1008), ('w', 0x1000, 0x1008), ('r', 0x1000, 0x1008), ('w', 0x1000, 0x1008)]
#guard accessTrace 0 (runOp (.ATOMICB .SWP .plain .W2 .W0 ⟨.X1⟩) ordered) ==
  some [('r', 0x1000, 0x1001), ('w', 0x1000, 0x1001), ('r', 0x1000, 0x1001), ('w', 0x1000, 0x1001)]
#guard accessTrace 0 (runOp (.CASH .plain .W0 .W2 ⟨.X1⟩) { ordered with regs.X0 := 0x2211 }) ==
  some [('r', 0x1000, 0x1002), ('w', 0x1000, 0x1002), ('r', 0x1000, 0x1002), ('w', 0x1000, 0x1002)]
#guard accessTrace 0 (runOp (.CAS .plain .X0 .X2 ⟨.X1⟩) ordered) ==
  some [('r', 0x1000, 0x1008), ('w', 0x1000, 0x1008), ('r', 0x1000, 0x1008)]
#guard accessTrace 1 (runOp (.CAS .plain .X0 .X2 ⟨.X1⟩) ordered) ==
  some [('r', 0x1000, 0x1008), ('w', 0x1000, 0x1008), ('r', 0x1000, 0x1008), ('w', 0x1000, 0x1008)]
#guard accessTrace 0 (runOp (.CASP .plain .X4 .X5 .X6 .X7 ⟨.X1⟩) { pairs with regs.X5 := 0 }) ==
  some [('r', 0x1000, 0x1010), ('w', 0x1000, 0x1010), ('r', 0x1000, 0x1010)]
#guard accessTrace 1 (runOp (.CASP .plain .X4 .X5 .X6 .X7 ⟨.X1⟩) { pairs with regs.X5 := 0 }) ==
  some [('r', 0x1000, 0x1010), ('w', 0x1000, 0x1010), ('r', 0x1000, 0x1010), ('w', 0x1000, 0x1010)]
#guard accessTrace 0 (runOp (.CASP .plain .W4 .W5 .W6 .W7 ⟨.X1⟩) { pairs with regs.X5 := 0x88776655 }) ==
  some [('r', 0x1000, 0x1008), ('w', 0x1000, 0x1008), ('r', 0x1000, 0x1008), ('w', 0x1000, 0x1008)]

/-! An atomic access at an address that is not a multiple of its size (twice the register size for a
pair) raises an Alignment fault, before any access. With `sp` as the base, `sp`'s own alignment is checked
first. -/

#guard [(runOp (.ATOMIC .ADD .plain .X2 .X0 ⟨.X1⟩) { ordered with regs.X1 := 0x1004 }, 0x1004#64, 8),
    (runOp (.ATOMICH .SWP .plain .W2 .W0 ⟨.X1⟩) { ordered with regs.X1 := 0x1001 }, 0x1001#64, 2),
    (runOp (.CAS .plain .W0 .W2 ⟨.X1⟩) { ordered with regs.X1 := 0x1002 }, 0x1002#64, 4),
    (runOp (.CASP .plain .X4 .X5 .X6 .X7 ⟨.X1⟩) { pairs with regs.X1 := 0x1008 }, 0x1008#64, 16),
    (runOp (.CASP .plain .W4 .W5 .W6 .W7 ⟨.X1⟩) { pairs with regs.X1 := 0x1004 }, 0x1004#64, 8)].all fun
  | (.alignment_fault addr bytes, addr', bytes') => addr == addr' && bytes == bytes'
  | _ => false

#guard [runOp (.ATOMICB .SET .plain .W2 .W0 ⟨.X1⟩) { ordered with regs.X1 := 0x1003 },
    runOp (.CASH .plain .W0 .W2 ⟨.X1⟩) { ordered with regs.X1 := 0x1006 },
    runOp (.CASP .plain .W4 .W5 .W6 .W7 ⟨.X1⟩) { pairs with regs.X1 := 0x1008 }].all fun e =>
  (e.run 0).toOption.isSome

#guard [runOp (.CASP .plain .X4 .X5 .X6 .X7 ⟨.SP⟩) { pairs with regs.SP := 0x1008 },
    runOp (.ATOMICB .ADD .plain .W2 .W0 ⟨.SP⟩) { ordered with regs.SP := 0x1001 }].all fun
  | .unaligned_sp sp => sp == 0x1008#64 || sp == 0x1001#64
  | _ => false

/-! With FEAT_PAuth, `paciasp` then `autiasp` (or the key B pair) with the same `sp` give back a
`x30` whose PAC field and bit 55 are clear. -/

example [Labels] (s : MachineData) (pa : PAuth) (key : PACKey) (p : Std.Rco Int64)
    (hpa : s.pauth = some pa) (h55 : pa.fieldMask.getLsbD 55 = false)
    (hx30 : s.regs.X30.toBitVec &&& (pa.fieldMask ||| 1#64 <<< 55) = 0)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    Operation.interp (.PACISP key) p s (fun s' => Operation.interp (.AUTISP key) p s' next jmp) jmp =
      next s := by
  have hsign : pa.sign key s.regs.X30.toBitVec s.regs.SP.toBitVec =
      some (s.regs.X30.toBitVec |||
        (computePAC s.regs.X30.toBitVec s.regs.SP.toBitVec (pa.key key) &&& pa.fieldMask)) := by
    simp only [PAuth.sign, hx30, beq_self_eq_true, ite_true]
  have hauth := PAuth.auth_sign pa key hsign h55
  simp only [Operation.interp, hpa, Reg64s.getRegOrZr, Reg64s.getRegOrSp, RegOrZr.base, RegOrSp.base,
    Reg64s.getRegOrZr64, Reg64s.getRegOrSp64, Reg64s.getXReg, BitVec.take, BitVec.extractLsb'_eq_self,
    hsign, MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.setXReg,
    UInt64.toBitVec_ofBitVec, hauth, UInt64.ofBitVec_toBitVec]
  cases s
  subst hpa
  rfl

/-! Without FEAT_PAuth, the hints are `nop`s. -/

#guard [Operation.BTI .C, .BTI .J, .BTI .JC, .PACISP .A, .PACISP .B, .AUTISP .A, .AUTISP .B].all fun op =>
  let s : MachineData := { regs := { X30 := 0xdeadbeef00000000, SP := 0x1000 } }
  match (letI : Labels := ⟨fun _ => none⟩
      Operation.interp (w := .W64) op ⟨0, 4⟩ s (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
  | .done st => st.data == s && st.pc == 4
  | _ => false

/-! A failed authentication faults. -/

#guard
  let pa : PAuth := ⟨0, 0, 0x007f000000000000⟩
  let s : MachineData := { regs := { X30 := 0x0001000000001234, SP := 0x1000 }, pauth := some pa }
  match (letI : Labels := ⟨fun _ => none⟩
      Operation.interp (w := .W64) (.AUTISP .A) ⟨0, 4⟩ s (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
  | .pac_fail => true
  | _ => false

/-! With FEAT_PAuth, `paciasp` then `retaa` (or `pacibsp` then `retab`) with the same `sp` returns to
`x30`, which keeps its signed value. -/

example [Labels] (s : MachineData) (pa : PAuth) (key : PACKey) (p : Std.Rco Int64)
    (hpa : s.pauth = some pa) (h55 : pa.fieldMask.getLsbD 55 = false)
    (hx30 : s.regs.X30.toBitVec &&& (pa.fieldMask ||| 1#64 <<< 55) = 0)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    Operation.interp (.PACISP key) p s (fun s' => Operation.interp (.RETA key) p s' next jmp) jmp =
      jmp (Int64.ofInt s.regs.X30.toBitVec.signed)
        { s with regs := s.regs.setXReg .X30 (s.regs.X30.toBitVec |||
          (computePAC s.regs.X30.toBitVec s.regs.SP.toBitVec (pa.key key) &&& pa.fieldMask)) } := by
  have hsign : pa.sign key s.regs.X30.toBitVec s.regs.SP.toBitVec =
      some (s.regs.X30.toBitVec |||
        (computePAC s.regs.X30.toBitVec s.regs.SP.toBitVec (pa.key key) &&& pa.fieldMask)) := by
    simp only [PAuth.sign, hx30, beq_self_eq_true, ite_true]
  have hauth := PAuth.auth_sign pa key hsign h55
  simp only [Operation.interp, hpa, Reg64s.getRegOrZr, Reg64s.getRegOrSp, RegOrZr.base, RegOrSp.base,
    Reg64s.getRegOrZr64, Reg64s.getRegOrSp64, Reg64s.getXReg, BitVec.take, BitVec.extractLsb'_eq_self,
    hsign, MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.setXReg,
    UInt64.toBitVec_ofBitVec, hauth]

/-! Without FEAT_PAuth, `retaa` and `retab` are undefined; a failed authentication faults. -/

#guard [PACKey.A, .B].all fun key =>
  match (letI : Labels := ⟨fun _ => none⟩
      Operation.interp (w := .W64) (.RETA key) ⟨0, 4⟩ { regs := { X30 := 0x1234 } }
        (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
  | .invalid_opcode => true
  | _ => false

#guard
  let pa : PAuth := ⟨0, 0, 0x007f000000000000⟩
  let s : MachineData := { regs := { X30 := 0x0001000000001234, SP := 0x1000 }, pauth := some pa }
  match (letI : Labels := ⟨fun _ => none⟩
      Operation.interp (w := .W64) (.RETA .B) ⟨0, 4⟩ s (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
  | .pac_fail => true
  | _ => false

/-! The exclusive monitor. `paths u e` lists every path through the effect tree `e`: the steps on it (the
permission checks, the labelled `exclusive_pass` outcome, the `undefined` choices of a `Bool`, `true` or
`false`, and the UNKNOWN values, all resolved to `u`), and its end, a state or an error. -/

private inductive Event
  | read (lo hi : Nat) | write (lo hi : Nat) | label (b : Bool) | choice (b : Bool) | unknown
  deriving BEq, Repr

private partial def paths (u : UInt64) : Effects → List (List Event × Except String MachineData)
  | .done st => [([], .ok st.data)]
  | .require_read_access p ok => (paths u (ok ())).map fun (es, r) => (.read p.lower.val p.upper.val :: es, r)
  | .require_write_access p ok => (paths u (ok ())).map fun (es, r) => (.write p.lower.val p.upper.val :: es, r)
  | .exclusive_pass k => [true, false].flatMap fun b => (paths u (k b)).map fun (es, r) => (.label b :: es, r)
  | @Kraken.Effects.undefined _ α inst k =>
    if inst.enumerated then
      [(-1 : UInt64), 0].flatMap fun h =>
        (paths u (k (Kraken.NondetSupportingType.from_hash (α := α) h))).map fun (es, r) =>
          (Event.choice (h != 0) :: es, r)
    else (paths u (k (Kraken.NondetSupportingType.from_hash (α := α) u))).map fun (es, r) => (.unknown :: es, r)
  | e => [([], (e.run 0).map (·.data))]

private def exclusive : MachineData := {
  regs := { X0 := 0x0102030405060708, X1 := 0x1000, X2 := 0x1111111111111111, X3 := 0x2222222222222222,
            X4 := 0x1004, X5 := 0x1800, SP := 0x1000 },
  dmem := (List.replicate 0x900 0xee).At 0x1000 }

/-- The `n` bytes from `addr`, each UNKNOWN one as the state holds it (`MachineData.unknownMem`). -/
private def bytesAt (s : MachineData) (addr : BitVec 64) (n : Nat) : List UInt8 :=
  (Mem.loadBytes (s.dmem.union s.unknownMem) addr n).getD []

private def unknowns (n : Nat) : List Event := List.replicate n .unknown

/-! A load-exclusive is a plain load that also marks the monitor with its access. A pair of words is one
read, a pair of doublewords two, the lower address first; either is one reservation, the first register's
half at the lower address. -/

#guard match paths 0 (runOp (.LDXR .X0 ⟨.X1⟩) exclusive) with
  | [([.read 0x1000 0x1008], .ok s)] =>
    s.regs.X0 == 0xeeeeeeeeeeeeeeee && s.excl == .exclusiveAccess ⟨0x1000, 8, false, true⟩
  | _ => false
#guard match paths 0 (runOp (.LDAXRB .W0 ⟨.SP⟩) { exclusive with dmem := (0xab : UInt8).At 0x1000 }) with
  | [([.read 0x1000 0x1001], .ok s)] => s.regs.X0 == 0xab && s.excl == .exclusiveAccess ⟨0x1000, 1, false, false⟩
  | _ => false
#guard match paths 0 (runOp (.LDXP .W2 .W3 ⟨.X1⟩)
    { exclusive with dmem := ([1, 0, 0, 0, 2, 0, 0, 0] : List UInt8).At 0x1000 }) with
  | [([.read 0x1000 0x1008], .ok s)] =>
    s.regs.X2 == 1 && s.regs.X3 == 2 && s.excl == .exclusiveAccess ⟨0x1000, 8, true, true⟩
  | _ => false
#guard match paths 0 (runOp (.LDAXP .X2 .X3 ⟨.X1⟩)
    { exclusive with dmem := ((List.range 16).map (·.toUInt8)).At 0x1000 }) with
  | [([.read 0x1000 0x1008, .read 0x1008 0x1010], .ok s)] =>
    s.regs.X2 == 0x0706050403020100 && s.regs.X3 == 0x0f0e0d0c0b0a0908 &&
    s.excl == .exclusiveAccess ⟨0x1000, 16, true, true⟩
  | _ => false

/-! An exclusive whose access is partly or wholly outside memory is not modelled: an error, before any
access. -/

private def outsideMemory (e : Effects) : Bool := match e with
  | .unimplemented msg => msg == exclusiveOutsideMemoryError
  | _ => false

#guard [runOp (.LDXR .X0 ⟨.X1⟩) { exclusive with dmem := ∅ },
    runOp (.LDXP .X2 .X3 ⟨.X1⟩) { exclusive with regs.X1 := 0x18f8 },
    runOp (.LDAXP .W2 .W3 ⟨.X1⟩) { exclusive with regs.X1 := 0x18fc },
    runOp (.STXRB .W0 .W2 ⟨.X1⟩) { exclusive with regs.X1 := 0xdead0000 },
    runOp (.STXR .W0 .X2 ⟨.X1⟩) { exclusive.reserve ⟨0x18fc, 8, false, true⟩ with regs.X1 := 0x18fc },
    runOp (.STXR .W0 .X2 ⟨.X1⟩) { exclusive.reserve ⟨0x1000, 8, false, true⟩ with regs.X1 := 0xdead0000 },
    runOp (.STXR .W0 .X2 ⟨.X1⟩) { exclusive.reserve ⟨0x1000, 8, false, true⟩ with regs.X1 := 0xdead0004 },
    runOp (.STXP .W0 .X2 .X3 ⟨.X1⟩) { exclusive.reserve ⟨0x18f8, 16, true, true⟩ with regs.X1 := 0x18f8 }].all
  outsideMemory

/-! Through a tagged pointer, one with a nonzero top byte, an exclusive is the error of top-byte-ignore,
which Kraken does not model, whether the pointer is to memory with its top byte ignored or memory holds
its whole address. -/

#guard [runOp (.LDXR .X0 ⟨.X1⟩) { exclusive with regs.X1 := 0xab00000000001000 },
    runOp (.STXR .W0 .X2 ⟨.X1⟩) { exclusive.reserve ⟨0x1000, 8, false, true⟩ with regs.X1 := 0xab00000000001000 },
    runOp (.LDXRB .W0 ⟨.X1⟩) { exclusive with regs.X1 := 0xab00000000001000, dmem := [0x5a].At 0xab00000000001000 },
    runOp (.STXRB .W0 .W2 ⟨.X1⟩) { exclusive.reserve ⟨0xab00000000001000, 1, false, true⟩ with
      regs.X1 := 0xab00000000001000, dmem := [0x5a].At 0xab00000000001000 }].all
  fun | .unimplemented msg => msg == exclusiveTaggedError | _ => false

/-! A misaligned load-exclusive raises an Alignment fault, after `sp`'s own check. The alignment of a pair
is that of its whole access. -/

#guard [(runOp (.LDXR .X0 ⟨.X1⟩) { exclusive with regs.X1 := 0x1004 }, 0x1004#64, 8),
    (runOp (.LDAXRH .W0 ⟨.X1⟩) { exclusive with regs.X1 := 0x1001 }, 0x1001#64, 2),
    (runOp (.LDXP .X2 .X3 ⟨.X1⟩) { exclusive with regs.X1 := 0x1008 }, 0x1008#64, 16),
    (runOp (.LDXP .W2 .W3 ⟨.X1⟩) { exclusive with regs.X1 := 0x1004 }, 0x1004#64, 8)].all fun
  | (.alignment_fault addr bytes, addr', bytes') => addr == addr' && bytes == bytes'
  | _ => false

#guard match runOp (.LDXRB .W0 ⟨.SP⟩) { exclusive with regs.SP := 0x1001 } with
  | .unaligned_sp sp => sp == 0x1001#64
  | _ => false

/-! Wherever a store-exclusive may fail, it may fail without an access (`choice true`), or check its
access first (`choice false`). With the monitor open it fails: status 1 and nothing stored, after the
store's write permission (so it faults where the store would), or without any access. -/

#guard match paths 0 (runOp (.STXR .W0 .X2 ⟨.X1⟩) exclusive) with
  | [([.choice true], .ok s0), ([.choice false, .write 0x1000 0x1008], .ok s1)] =>
    s0.regs.X0 == 1 && s0.dmem == exclusive.dmem && s0.excl == .openAccess && s1 == s0
  | _ => false

/-! An exact match (address, size and number of registers) reaches the labelled outcome: on `true`,
after the validity of the store, the store and status 0; on `false` status 1 and nothing stored, without
an access or after the write permission. All open the monitor. A pair is one store, the first register at the lower
address. -/

#guard match paths 0 (runOp (.STXR .W0 .X2 ⟨.X1⟩) (exclusive.reserve ⟨0x1000, 8, false, true⟩)) with
  | [([.label true, .write 0x1000 0x1008], .ok s1), ([.label false, .choice true], .ok sf),
     ([.label false, .choice false, .write 0x1000 0x1008], .ok s0)] =>
    s1.regs.X0 == 0 && bytesAt s1 0x1000 8 == List.replicate 8 0x11 && s1.excl == .openAccess &&
    s0.regs.X0 == 1 && s0.dmem == exclusive.dmem && s0.excl == .openAccess && sf == s0
  | _ => false

#guard match paths 0 (runOp (.STLXRH .W0 .W2 ⟨.SP⟩) (exclusive.reserve ⟨0x1000, 2, false, false⟩)) with
  | [([.label true, .write 0x1000 0x1002], .ok s1), ([.label false, .choice true], .ok _),
     ([.label false, .choice false, .write 0x1000 0x1002], .ok s0)] =>
    s1.regs.X0 == 0 && bytesAt s1 0x1000 3 == [0x11, 0x11, 0xee] && s0.regs.X0 == 1
  | _ => false

#guard match paths 0 (runOp (.STXP .W0 .X2 .X3 ⟨.X1⟩) (exclusive.reserve ⟨0x1000, 16, true, true⟩)) with
  | [([.label true, .write 0x1000 0x1010], .ok s1), ([.label false, .choice true], .ok _),
     ([.label false, .choice false, .write 0x1000 0x1010], .ok s0)] =>
    s1.regs.X0 == 0 && bytesAt s1 0x1000 16 == List.replicate 8 0x11 ++ List.replicate 8 0x22 &&
    s0.regs.X0 == 1 && s0.dmem == exclusive.dmem
  | _ => false

/-! The same address and size with another number of registers (an `ldxp` of two words and an `stxr`
of a doubleword, or the reverse): a Data Abort, or a store with status 0, or a failure, without or with
the store's write permission. -/

#guard [(runOp (.STXR .W0 .X2 ⟨.X1⟩) (exclusive.reserve ⟨0x1000, 8, true, true⟩), List.replicate 8 0x11),
    (runOp (.STXP .W0 .W2 .W3 ⟨.X1⟩) (exclusive.reserve ⟨0x1000, 8, false, true⟩),
      List.replicate 4 0x11 ++ List.replicate 4 0x22)].all fun (e, stored) =>
  match paths 0 e with
  | [([.choice true], .error a), ([.choice false, .choice true, .write 0x1000 0x1008], .ok s1),
     ([.choice false, .choice false, .choice true], .ok s0'),
     ([.choice false, .choice false, .choice false, .write 0x1000 0x1008], .ok s0)] =>
    a.startsWith "Data Abort on a 8-byte access" &&
    s1.regs.X0 == 0 && bytesAt s1 0x1000 8 == stored && s1.excl == .openAccess &&
    s0.regs.X0 == 1 && s0.dmem == exclusive.dmem && s0.excl == .openAccess && s0' == s0
  | _ => false

/-! The same address and another size: the block of the larger size and the status are UNKNOWN, without an
access or after the write permission of the store's own bytes. The monitor opens. A smaller store-exclusive is
within the reservation, so it is never rejected early. -/

#guard [((0 : UInt64), (0x00 : UInt8), (0 : UInt64)), (-1, 0xff, 0xffffffff)].all fun (u, byte, status) =>
  match paths u (runOp (.STXR .W0 .W2 ⟨.X1⟩) (exclusive.reserve ⟨0x1000, 8, false, true⟩)) with
  | [(esf, .ok sf), (es, .ok s)] =>
    esf == .choice true :: unknowns 9 && sf == s &&
    es == .choice false :: .write 0x1000 0x1004 :: unknowns 9 &&
    bytesAt s 0x1000 9 == List.replicate 8 byte ++ [0xee] && s.regs.X0 == status && s.excl == .openAccess
  | _ => false

/-! The same address, size and number of registers, with another TagChecked property (a load-exclusive with
an `sp` base and a store-exclusive with another base, or the reverse): as for another size, the status
and the data UNKNOWN, with no labelled outcome. With another number of registers too, the Data Abort, or
those outcomes. -/

#guard [(exclusive.reserve ⟨0x1000, 8, false, false⟩, (runOp (.STXR .W0 .X2 ⟨.X1⟩) ·)),
    ({ exclusive.reserve ⟨0x1000, 8, false, true⟩ with regs.SP := 0x1000 }, (runOp (.STXR .W0 .X2 ⟨.SP⟩) ·))].all
  fun (s, op) => match paths 0 (op s) with
  | [(esf, .ok sf), (es, .ok s')] =>
    esf == .choice true :: unknowns 9 && sf == s' && s'.regs.X0 == 0 && s'.excl == .openAccess &&
    es == .choice false :: .write 0x1000 0x1008 :: unknowns 9 &&
    (List.range 8).all fun i => s'.unknownMem.contains (0x1000 + BitVec.ofNat 64 i)
  | _ => false

#guard match paths 0 (runOp (.STXR .W0 .X2 ⟨.X1⟩) (exclusive.reserve ⟨0x1000, 8, true, false⟩)) with
  | ([.choice true], .error a) :: rest =>
    a.startsWith "Data Abort on a 8-byte access" && rest.length == 2 &&
    rest.all fun (es, _) => !es.any (· matches .label _)
  | _ => false

/-! The UNKNOWN bytes leave `dmem` for `unknownMem`. A load of one takes a fresh UNKNOWN value, whatever the
state holds and whatever an earlier load took, and leaves it UNKNOWN; a store makes it known again. -/

private def mismatched : MachineData :=
  match paths 0 (runOp (.STXR .W0 .W2 ⟨.X1⟩) (exclusive.reserve ⟨0x1000, 8, false, true⟩)) with
  | [_, (_, .ok s)] => s
  | _ => exclusive

#guard (List.range 8).all fun i =>
  let a := 0x1000 + BitVec.ofNat 64 i
  !mismatched.dmem.contains a && mismatched.unknownMem.get? a == some 0

#guard match paths 0 (runOp (.LDR .X5 (.addr { base := .X4, off := 0 })) mismatched) with
  | [(es, .ok s)] =>
    es == .read 0x1004 0x100c :: unknowns 4 && s.regs.X5 == 0xeeeeeeee00000000 &&
    s.unknownMem == mismatched.unknownMem
  | _ => false

#guard [((0 : UInt64), (0 : UInt64)), (-1, 0xffffffffffffffff)].all fun (u, v) =>
  match (runOp (.LDAR .X5 ⟨.X1⟩) mismatched).run u with
  | .ok s => s.data.regs.X5 == v
  | .error _ => false

#guard match (runOp (.STR .X2 { base := .X1, off := 0 }) mismatched).run 0 with
  | .ok s => s.data.unknownMem.isEmpty && bytesAt s.data 0x1000 8 == List.replicate 8 0x11 &&
    match paths 0 (runOp (.LDAR .X5 ⟨.X1⟩) s.data) with
    | [([.read 0x1000 0x1008], .ok s')] => s'.regs.X5 == 0x1111111111111111
    | _ => false
  | .error _ => false

/-! A device callback sees the UNKNOWN bytes of memory at fresh UNKNOWN values (`MachineData.deviceView`),
here all zeros and all ones, whatever value the state holds for them. One it writes with another value is
known after it; one it returns with the value it saw stays UNKNOWN, written or not. -/

#guard [((0 : UInt64), (0 : UInt8)), (-1, 0xff)].all fun (u, b) =>
  let s : MachineData := { regs.X1 := 0x1004, dmem := (List.replicate 4 0xee).At 0x1000,
                           unknownMem := (List.replicate 4 0x5a).At 0x1004 }
  match runOp (.LDR .X5 (.addr { base := .X1, off := 0 })) s with
  | .require_read_access _ ok => match ok () with
    | @Kraken.Effects.undefined _ α _ k => match k (Kraken.NondetSupportingType.from_hash (α := α) u) with
      | .nonmem_load view 0x1004 64 ret =>
        view.get? 0x1000 == some 0xee && view.get? 0x1005 == some b &&
        match ret 0 ((view.insert 0x1004 0x77).insert 0x1006 b) with
        | .done st =>
          st.data.dmem.get? 0x1004 == some 0x77 && !st.data.unknownMem.contains 0x1004 &&
          [0x1005, 0x1006].all fun a => st.data.unknownMem.get? a == some 0x5a && !st.data.dmem.contains a
        | _ => false
      | _ => false
    | _ => false
  | _ => false

/-! Another address, in the granule or not: the data of the load-exclusive's access and of the
store-exclusive's is UNKNOWN, each at its own size, and so are the status and the monitor, which is Open or
still marked by the load-exclusive, without an access or after the write permission of the store's own
bytes. A store-exclusive outside the reservation may also be rejected early, with status 1, nothing
accessed and the monitor still marked. -/

#guard [((0 : UInt64), (0x00 : UInt8), (0 : UInt64)), (-1, 0xff, 0xffffffff)].all fun (u, byte, status) =>
  match paths u (runOp (.STXR .W0 .W2 ⟨.X4⟩) (exclusive.reserve ⟨0x1008, 8, false, true⟩)) with
  | [([.choice true], .ok sr), (esf, .ok sf), (es, .ok s)] =>
    sr.regs.X0 == 1 && sr.dmem == exclusive.dmem && sr.excl == .exclusiveAccess ⟨0x1008, 8, false, true⟩ &&
    esf == [.choice false, .choice true] ++ unknowns 13 && sf == s &&
    es == [.choice false, .choice false] ++ .write 0x1004 0x1008 :: unknowns 13 &&
    bytesAt s 0x1000 0x11 == List.replicate 4 0xee ++ List.replicate 12 byte ++ [0xee] &&
    s.regs.X0 == status && s.excl == .unknown ⟨0x1008, 8, false, true⟩
  | _ => false

#guard match paths (-1) (runOp (.STXRB .W0 .W2 ⟨.X1⟩) (exclusive.reserve ⟨0x1800, 1, false, true⟩)) with
  | [([.choice true], .ok _), (esf, .ok sf), (es, .ok s)] =>
    esf == [.choice false, .choice true] ++ unknowns 3 && sf == s &&
    es == [.choice false, .choice false] ++ .write 0x1000 0x1001 :: unknowns 3 &&
    bytesAt s 0x1800 1 == [0xff] && bytesAt s 0x1000 1 == [0xff] && s.regs.X0 == 0xffffffff
  | _ => false

-- A 16-byte `ldxp` reservation and a byte store-exclusive at the last byte of memory: each block at its
-- own size, so nothing outside memory is touched.
#guard match paths (-1) (runOp (.STXRB .W0 .W2 ⟨.X1⟩)
    { exclusive.reserve ⟨0x18e0, 16, true, true⟩ with regs.X1 := 0x18ff }) with
  | [([.choice true], .ok _), (esf, .ok sf), (es, .ok s)] =>
    esf == [.choice false, .choice true] ++ unknowns 18 && sf == s &&
    es == [.choice false, .choice false] ++ .write 0x18ff 0x1900 :: unknowns 18 &&
    bytesAt s 0x18e0 0x20 == List.replicate 16 0xff ++ List.replicate 15 0xee ++ [0xff]
  | _ => false

/-! With the monitor UNKNOWN, it is Open (so the store-exclusive fails), or still marked by its
load-exclusive, against which the store-exclusive is classified again: here an exact match, and another
size. -/

#guard match paths 0 (runOp (.STXR .W0 .X2 ⟨.X1⟩) { exclusive with excl := .unknown ⟨0x1000, 8, false, true⟩ }) with
  | [([.choice true, .label true, .write 0x1000 0x1008], .ok s1),
     ([.choice true, .label false, .choice true], .ok sf),
     ([.choice true, .label false, .choice false, .write 0x1000 0x1008], .ok s0),
     ([.choice false, .choice true], .ok s0'), ([.choice false, .choice false, .write 0x1000 0x1008], .ok s0'')] =>
    s1.regs.X0 == 0 && bytesAt s1 0x1000 8 == List.replicate 8 0x11 && s1.excl == .openAccess &&
    s0.regs.X0 == 1 && s0.dmem == exclusive.dmem && sf == s0 && s0' == s0 && s0'' == s0
  | _ => false

#guard match paths (-1) (runOp (.STXR .W0 .W2 ⟨.X1⟩) { exclusive with excl := .unknown ⟨0x1000, 8, false, true⟩ }) with
  | [(esf, .ok sf), (es, .ok s1), ([.choice false, .choice true], .ok s0),
     ([.choice false, .choice false, .write 0x1000 0x1004], .ok _)] =>
    esf == [.choice true, .choice true] ++ unknowns 9 && sf == s1 &&
    es == [.choice true, .choice false] ++ .write 0x1000 0x1004 :: unknowns 9 &&
    s1.regs.X0 == 0xffffffff && bytesAt s1 0x1000 8 == List.replicate 8 0xff && s1.excl == .openAccess &&
    s0.regs.X0 == 1 && s0.dmem == exclusive.dmem
  | _ => false

/-! A misaligned store-exclusive never stores. With an exact match (unreachable from a load-exclusive,
which faults first, so seeded here) it raises an Alignment fault. Without one it either faults or fails,
whatever the monitor, and a failure makes no access or checks the write permission. Mismatched, the data
is UNKNOWN as for an aligned store-exclusive. -/

#guard match runOp (.STXR .W0 .X2 ⟨.X4⟩) (exclusive.reserve ⟨0x1004, 8, false, true⟩) with
  | .alignment_fault addr bytes => addr == 0x1004#64 && bytes == 8
  | _ => false

-- Open: status 1.
#guard match paths 0 (runOp (.STXR .W0 .X2 ⟨.X4⟩) exclusive) with
  | [([.choice true], .error e), ([.choice false, .choice true], .ok s0),
     ([.choice false, .choice false, .write 0x1004 0x100c], .ok s0')] =>
    e.startsWith "Data Abort: Alignment fault on a 8-byte access" &&
    s0.regs.X0 == 1 && s0.dmem == exclusive.dmem && s0.excl == .openAccess && s0' == s0
  | _ => false

-- Mismatched: an UNKNOWN status and UNKNOWN data, the monitor UNKNOWN after another address. Outside the
-- reservation, it may also be rejected early.
#guard [((0 : UInt64), (0x00 : UInt8), (0 : UInt64)), (-1, 0xff, 0xffffffff)].all fun (u, byte, status) =>
  match paths u (runOp (.STXR .W0 .X2 ⟨.X4⟩) (exclusive.reserve ⟨0x1004, 8, true, true⟩)) with
  | [([.choice true], .error e), (es0, .ok s0), (es0', .ok s0')] =>
    e.startsWith "Data Abort: Alignment fault on a 8-byte access" &&
    es0 == [.choice false, .choice true] ++ unknowns 9 &&
    es0' == [.choice false, .choice false, .write 0x1004 0x100c] ++ unknowns 9 &&
    s0.regs.X0 == status && bytesAt s0 0x1004 8 == List.replicate 8 byte && s0.excl == .openAccess && s0' == s0
  | _ => false

-- After an aligned `ldxr x` at 0x1000 and a misaligned `stxr x` at 0x1004, both blocks are UNKNOWN on every
-- outcome that is not rejected early, with or without an access.
#guard [(⟨0x1000, 8, false, true⟩, Monitor.unknown ⟨0x1000, 8, false, true⟩, 17, 0x1000, 12),
    (⟨0x1004, 4, false, true⟩, .openAccess, 9, 0x1004, 8),
    (⟨0x1800, 8, false, true⟩, .unknown ⟨0x1800, 8, false, true⟩, 17, 0x1004, 8)].all fun (r, after, n, a, k) =>
  [((0 : UInt64), (0x00 : UInt8), (0 : UInt64)), (-1, 0xff, 0xffffffff)].all fun (u, byte, status) =>
  match paths u (runOp (.STXR .W0 .X2 ⟨.X4⟩) (exclusive.reserve r)) with
  | [([.choice true], .error _), ([.choice false, .choice true], .ok sr), (es0, .ok s0), (es0', .ok s0')] =>
    sr.regs.X0 == 1 && sr.dmem == exclusive.dmem && sr.excl == .exclusiveAccess r &&
    es0 == [.choice false, .choice false, .choice true] ++ unknowns n &&
    es0' == [.choice false, .choice false, .choice false, .write 0x1004 0x100c] ++ unknowns n &&
    s0.regs.X0 == status && bytesAt s0 a k == List.replicate k byte && s0.excl == after && s0' == s0
  | _ => false

-- UNKNOWN: Open, or still marked.
#guard match paths 0 (runOp (.STXR .W0 .X2 ⟨.X4⟩) { exclusive with excl := .unknown ⟨0x1000, 8, false, true⟩ }) with
  | [([.choice true, .choice true], .error _), ([.choice true, .choice false, .choice true], .ok sr),
     (es1, .ok s1), (es1', .ok _),
     ([.choice false, .choice true], .error _), ([.choice false, .choice false, .choice true], .ok s0),
     ([.choice false, .choice false, .choice false, .write 0x1004 0x100c], .ok _)] =>
    sr.regs.X0 == 1 && sr.excl == .exclusiveAccess ⟨0x1000, 8, false, true⟩ &&
    es1 == [.choice true, .choice false, .choice false, .choice true] ++ unknowns 17 &&
    es1' == [.choice true, .choice false, .choice false, .choice false, .write 0x1004 0x100c] ++ unknowns 17 &&
    s1.regs.X0 == 0 && bytesAt s1 0x1000 12 == List.replicate 12 0 &&
    s0.regs.X0 == 1 && s0.dmem == exclusive.dmem
  | _ => false

#guard match paths 0 (runOp (.STXP .W0 .X2 .X3 ⟨.X1⟩)
    { exclusive.reserve ⟨0x1000, 16, true, true⟩ with regs.X1 := 0x1008 }) with
  | [([.choice true], .error _), ([.choice false, .choice true], .ok _), (es0, .ok s0), (es0', .ok _)] =>
    es0 == [.choice false, .choice false, .choice true] ++ unknowns 33 &&
    es0' == [.choice false, .choice false, .choice false, .write 0x1008 0x1018] ++ unknowns 33 &&
    s0.regs.X0 == 0 && bytesAt s0 0x1000 0x18 == List.replicate 0x18 0
  | _ => false

/-! After `ldxr w`, a rejected `stxr x` at the same address keeps the reservation, so a following
`stxr w` there matches it exactly. -/

#guard match paths 0 (runOp (.STXR .W0 .X2 ⟨.X1⟩) (exclusive.reserve ⟨0x1000, 4, false, true⟩)) with
  | ([.choice true], .ok sr) :: _ =>
    sr.regs.X0 == 1 && sr.dmem == exclusive.dmem &&
    match paths 0 (runOp (.STXR .W5 .W2 ⟨.X1⟩) sr) with
    | [([.label true, .write 0x1000 0x1004], .ok s1), ([.label false, .choice true], .ok _),
       ([.label false, .choice false, .write 0x1000 0x1004], .ok _)] =>
      s1.regs.X5 == 0 && bytesAt s1 0x1000 5 == [0x11, 0x11, 0x11, 0x11, 0xee]
    | _ => false
  | _ => false

/-! With `sp` as the base, `sp`'s alignment is checked first, even with a matching reservation. -/

#guard match runOp (.STXR .W0 .X2 ⟨.SP⟩) { exclusive.reserve ⟨0x1008, 8, false, false⟩ with regs.SP := 0x1008 } with
  | .unaligned_sp sp => sp == 0x1008#64
  | _ => false

/-! `clrex` opens the monitor; other loads and stores leave it as it is. -/

#guard [exclusive.reserve ⟨0x1000, 8, false, true⟩, { exclusive with excl := .unknown ⟨0x1000, 8, false, true⟩ }].all fun s =>
  match runOp .CLREX s with
  | .done st => st.data == exclusive
  | _ => false

#guard [runOp (.STR .X2 { base := .X1, off := 0 }) (exclusive.reserve ⟨0x1000, 8, false, true⟩),
    runOp (.STLR .X2 ⟨.X1⟩) (exclusive.reserve ⟨0x1000, 8, false, true⟩),
    runOp (.LDAR .X0 ⟨.X5⟩) (exclusive.reserve ⟨0x1000, 8, false, true⟩)].all fun e =>
  match e.run 0 with
  | .ok st => st.data.excl == .exclusiveAccess ⟨0x1000, 8, false, true⟩
  | .error _ => false

/-! `evalWith` takes the outcome of each labelled store-exclusive from its list, and fails when the list
runs out. -/

private def runWith (ops : List (Operation .W64)) (outs : List Bool) (data : MachineData) :
    Except String MachineData :=
  let prog := .label "main" :: ops.map (fun op => .instr ⟨.W64, op⟩)
  let exe := Program.fakeLayout prog
  letI := exe.labels
  (Executable.evalWith exe outs { data, pc := Kraken.label! "main" } (·.pc == exe.addrOf prog.length)).map (·.1.data)

private def retry : List (Operation .W64) :=
  [.LDXR .X0 ⟨.X1⟩, .STXR .W3 .X2 ⟨.X1⟩, .LDXR .X0 ⟨.X1⟩, .STXR .W4 .X2 ⟨.X1⟩]

#guard match runWith retry [false, true] exclusive with
  | .ok s => s.regs.X3 == 1 && s.regs.X4 == 0 && bytesAt s 0x1000 8 == List.replicate 8 0x11
  | .error _ => false
#guard match runWith retry [false, false] exclusive with
  | .ok s => s.regs.X3 == 1 && s.regs.X4 == 1 && s.dmem == exclusive.dmem
  | .error _ => false
#guard match runWith retry [true] exclusive with
  | .error e => e == Kraken.Effects.noOutcomeLeft
  | .ok _ => false
#guard match runWith [.STXR .W3 .X2 ⟨.X1⟩] [] exclusive with
  | .ok s => s.regs.X3 == 1
  | .error _ => false

/-! A retry loop, `ldxr; stxr; cbnz`, on memory it may write: the default evaluator (`Executable.eval`,
which resolves the choices by a hash of the registers) takes the access and the store, so it ends after
one pass; `evalWith` retries as often as its outcomes fail. -/

private def retryLoop : List (Operation .W64) :=
  [.LDXR .X0 ⟨.X1⟩, .STXR .W3 .X2 ⟨.X1⟩, .CBNZ .X3 (.label "main")]

#guard
  let prog := .label "main" :: retryLoop.map (fun op => .instr ⟨.W64, op⟩)
  let exe := Program.fakeLayout prog
  letI := exe.labels
  match Executable.eval exe { data := exclusive, pc := Kraken.label! "main" } (·.pc == exe.addrOf prog.length) with
  | .ok s => s.data.regs.X3 == 0 && bytesAt s.data 0x1000 8 == List.replicate 8 0x11
  | .error _ => false

/-- The registers of a retry loop `ldxr x2; stxr w3, x4; cbnz x3` at `sp - 16`, whose hash at the
store-exclusive is all ones: the store-exclusive still stores, whatever the hash. -/
private def allOnesRetry : MachineData := {
  regs := { X1 := 0xcafe1f0, X3 := 1, X30 := 0x364b9d0a1005c88c, SP := 0xcafe200 },
  dmem := (List.replicate 16 0xff).At 0xcafe1f0 }

#guard hash { allOnesRetry.regs with X2 := 0xffffffffffffffff } == -1

#guard
  let prog : Program := .label "main" :: [Operation.LDXR .X2 ⟨.X1⟩, .STXR .W3 .X4 ⟨.X1⟩,
    .CBNZ .X3 (.label "main")].map (fun op => .instr ⟨.W64, op⟩)
  let exe := Program.fakeLayout prog
  letI := exe.labels
  match Executable.eval exe { data := allOnesRetry, pc := Kraken.label! "main" } (·.pc == exe.addrOf prog.length) with
  | .ok s => s.data.regs.X3 == 0 && bytesAt s.data 0xcafe1f0 8 == List.replicate 8 0
  | .error _ => false

#guard match runWith retryLoop [false, false, true] exclusive with
  | .ok s => s.regs.X3 == 0 && bytesAt s 0x1000 8 == List.replicate 8 0x11
  | .error _ => false
#guard match runWith retryLoop [false, false] exclusive with
  | .error e => e == Kraken.Effects.noOutcomeLeft
  | .ok _ => false

/-! The CONSTRAINED UNPREDICTABLE register overlaps: the instruction is UNDEFINED, or a NOP, or, for `ldxp`
with one destination twice, it loads and the register is UNKNOWN; for a store-exclusive with the status
register a transfer register, it stores an UNKNOWN value; with the status register the base, at an
UNKNOWN address. -/

#guard match paths 0 (runOp (.LDXP .X0 .X0 ⟨.X1⟩) exclusive) with
  | [([.choice true], .error e), ([.choice false, .choice true], .ok sn),
     ([.choice false, .choice false, .read 0x1000 0x1008, .read 0x1008 0x1010, .unknown], .ok s)] =>
    e.startsWith "#UD" && sn == exclusive &&
    s.regs.X0 == 0 && s.excl == .exclusiveAccess ⟨0x1000, 16, true, true⟩
  | _ => false

#guard match paths 0 (runOp (.STXR .W0 .X0 ⟨.X1⟩) (exclusive.reserve ⟨0x1000, 8, false, true⟩)) with
  | ([.choice true], .error e) :: ([.choice false, .choice true], .ok sn) :: rest =>
    e.startsWith "#UD" && sn == exclusive.reserve ⟨0x1000, 8, false, true⟩ &&
    rest.any fun
      | (es, .ok s) =>
        es == [.choice false, .choice false, .label true, .write 0x1000 0x1008] ++ unknowns 8 &&
        bytesAt s 0x1000 8 == List.replicate 8 0 && s.regs.X0 == 0 &&
        (List.range 8).all fun i => s.unknownMem.contains (0x1000 + BitVec.ofNat 64 i)
      | _ => false
  | _ => false

-- Both registers of a pair: each stored byte is UNKNOWN, the upper half's among them.
#guard match paths (-1) (runOp (.STXP .W2 .X2 .X3 ⟨.X1⟩) (exclusive.reserve ⟨0x1000, 16, true, true⟩)) with
  | _ :: _ :: rest => rest.any fun
      | (es, .ok s) =>
        es == [.choice false, .choice false, .label true, .write 0x1000 0x1010] ++ unknowns 16 &&
        bytesAt s 0x1000 16 == List.replicate 16 0xff && s.dmem.size + 16 == exclusive.dmem.size
      | _ => false
  | _ => false

-- Here the UNKNOWN address, all zeros, is outside memory.
#guard match paths 0 (runOp (.STXR .W1 .X2 ⟨.X1⟩) exclusive) with
  | [([.choice true], .error _), ([.choice false, .choice true], .ok sn), ([.choice false, .choice false, .unknown], .error e)] =>
    sn == exclusive && e == exclusiveOutsideMemoryError
  | _ => false

/-! `exclusive_pass` is a demonic choice: `All` requires both outcomes. -/

example (post : MachineState → Prop) (k : Bool → Effects) :
    (Kraken.Effects.exclusive_pass k).All post ↔ (k false).All post ∧ (k true).All post := by
  simp only [Kraken.Effects.All_exclusive_pass]

#guard !(Kraken.Effects.exclusive_pass (Data := MachineData) fun _ => .done ⟨{}, 0⟩).deterministic
