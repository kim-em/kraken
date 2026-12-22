module

import Kraken.AArch64.Semantics
meta import Kraken.AArch64.Semantics
import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Parser
import Kraken.Tactics

open Kraken (Labels)
open Kraken.AArch64

/-- A PAC algorithm (see `PACFunction`) that mixes all of its inputs, for the tests below. -/
@[instance_reducible] private def testPAC : PACFunction where
  computePAC data modifier key :=
    let x := (data ^^^ modifier.rotateLeft 29 ^^^ key.extractLsb' 0 64) * 0x9e3779b97f4a7c15
    let x := (x ^^^ x >>> 31 ^^^ key.extractLsb' 64 64) * 0xbf58476d1ce4e5b9
    x ^^^ x >>> 29

attribute [local instance] testPAC

/-! `interp!` and `B_cond` resolve labels through the `Labels` instance. -/

@[instance_reducible] private def known : Labels := ⟨fun l => if l == "known" then some 16 else none⟩

-- The other tests use no relocation operators.
attribute [local instance] SymbolResolver.empty

#guard (letI := known; ConstExpr.interp! (.add (.label "known") (.int64 4)) ⟨0, 5⟩) == 20

#guard match (letI := known
    Operation.interp (w := .W64) (.B_cond .EQ (.label "known")) ⟨0, 4⟩
      { status := { n := false, z := true, c := false, v := false } }
      (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
  | .done st => st.pc == 16
  | _ => false

/-! The GOT and TLS operators read the values that the linker supplies from the `SymbolResolver`. -/

/-- `foo`'s GOT entry at `0x1008`, `tv`'s at `0x2008` and its TLS descriptor at `0x2010`, and the
offsets of `tv`, `tw` and `arr` from the thread pointer. -/
@[instance_reducible] private def linked : SymbolResolver where
  symbol?
    | .gotEntry .got, "foo" => some 0x1008
    | .gotEntry .gottprel, "tv" => some 0x2008
    | .gotEntry .tlsdesc, "tv" => some 0x2010
    | .tprel, "tv" => some 0x123456
    | .tprel, "tw" => some 0x2468
    | .tprel, "arr" => some 0x12ff8
    | _, _ => none

/-- Run `prog` from `main` to its end, from the state `data exe`, with the symbol values of `linked`. -/
private def runLinked (prog : Program) (data : Executable → MachineData) : Option MachineData :=
  let exe := Program.fakeLayout prog
  letI := exe.labels
  letI := linked
  let done (st : MachineState) := st.pc == exe.addrOf prog.length
  ((Executable.eval exe { data := data exe, pc := Kraken.label! "main" } done).map (·.data)).toOption

-- `foo`'s GOT entry holds `0x1234`, and `tv`'s holds its offset from the thread pointer.
private def gotData (_ : Executable) : MachineData :=
  { dmem := Mem.storeInt (Mem.storeInt {} 0x1008 8 0x1234) 0x2008 8 0x123456, tpidrEL0 := 0x7000_0000 }

-- `adrp` takes the page of a GOT entry, `adr` its address.
#guard (runLinked ⸨prog| main: adrp x0, :got:foo ⸩ gotData).map (·.regs.X0) == some 0x1000
#guard (runLinked ⸨prog| main: adrp x0, :tlsdesc:tv ⸩ gotData).map (·.regs.X0) == some 0x2000
#guard (runLinked ⸨prog| main: adr x0, :tlsdesc:tv ⸩ gotData).map (·.regs.X0) == some 0x2010

-- A GOT load, by page and offset or by a literal load.
#guard (runLinked ⸨prog|
  main:
    adrp x0, :got:foo
    ldr x0, [x0, :got_lo12:foo] ⸩ gotData).map (·.regs.X0) == some 0x1234
#guard (runLinked ⸨prog| main: ldr x0, :got:foo ⸩ gotData).map (·.regs.X0) == some 0x1234

-- Initial-exec TLS loads the offset of `tv` from its GOT entry.
#guard (runLinked ⸨prog|
  main:
    adrp x0, :gottprel:tv
    ldr x0, [x0, :gottprel_lo12:tv]
    mrs x1, tpidr_el0
    add x0, x1, x0 ⸩ gotData).map (·.regs.X0) == some 0x7012_3456
#guard (runLinked ⸨prog|
  main:
    ldr x0, :gottprel:tv
    mrs x1, tpidr_el0
    add x0, x1, x0 ⸩ gotData).map (·.regs.X0) == some 0x7012_3456

-- Local-exec TLS adds the offset of `tv` in two halves; `:tprel_hi12:` is shifted even without `lsl #12`.
#guard (runLinked ⸨prog|
  main:
    mrs x1, tpidr_el0
    add x0, x1, :tprel_hi12:tv, lsl #12
    add x0, x0, :tprel_lo12_nc:tv ⸩ gotData).map (·.regs.X0) == some 0x7012_3456
#guard (runLinked ⸨prog|
  main:
    mrs x1, tpidr_el0
    add x0, x1, :tprel_hi12:tv
    add x0, x0, :tprel_lo12_nc:tv ⸩ gotData).map (·.regs.X0) == some 0x7012_3456

-- The addend enters the offset before it is split, so `0x12ff8 + 12` carries into the high half.
#guard (runLinked ⸨prog|
  main:
    mrs x1, tpidr_el0
    add x0, x1, :tprel_hi12:arr+12, lsl #12
    add x0, x0, :tprel_lo12_nc:arr+12 ⸩ gotData).map (·.regs.X0) == some 0x7001_3004

-- `add` keeps the shift written on `:tprel_lo12_nc:`.
#guard (runLinked ⸨prog| main: add x0, x1, :tprel_lo12_nc:tv, lsl #12 ⸩ gotData).map (·.regs.X0) ==
  some 0x45_6000

-- A local-exec load of `tw`.
#guard (runLinked ⸨prog|
  main:
    mrs x1, tpidr_el0
    add x1, x1, :tprel_hi12:tw, lsl #12
    ldr w0, [x1, :tprel_lo12_nc:tw] ⸩
  fun _ => { dmem := Mem.storeInt {} 0x7000_2468 4 0xabcd, tpidrEL0 := 0x7000_0000 }).map
    (·.regs.X0) == some 0xabcd

/-- `tv`'s TLS descriptor at `0x2010` holds the address of `resolver`, which returns the descriptor's
argument, the offset of `tv` (as glibc's `_dl_tlsdesc_return` does). -/
private def tlsdescData (exe : Executable) : MachineData :=
  letI := exe.labels
  { dmem := Mem.storeInt (Mem.storeInt {} 0x2010 8 (Kraken.label! "resolver").toInt) 0x2018 8 0x123456,
    tpidrEL0 := 0x7000_0000 }

-- The TLS descriptor call sequences, unrelaxed: `blr x1` calls the descriptor's function.
#guard (runLinked ⸨prog|
  main:
    adrp x0, :tlsdesc:tv
    ldr x1, [x0, :tlsdesc_lo12:tv]
    add x0, x0, :tlsdesc_lo12:tv
    blr x1
    mrs x1, tpidr_el0
    add x0, x1, x0
    b done
  resolver:
    ldr x0, [x0, #8]
    ret
  done: ⸩ tlsdescData).map (·.regs.X0) == some 0x7012_3456
#guard (runLinked ⸨prog|
  main:
    ldr x1, :tlsdesc:tv
    adr x0, :tlsdesc:tv
    blr x1
    mrs x1, tpidr_el0
    add x0, x1, x0
    b done
  resolver:
    ldr x0, [x0, #8]
    ret
  done: ⸩ tlsdescData).map (·.regs.X0) == some 0x7012_3456

private def localExec : Program := ⸨prog|
  mrs x1, tpidr_el0
  add x0, x1, :tprel_hi12:tv, lsl #12
  add x0, x0, :tprel_lo12_nc:tv ⸩

-- A proof assumes what it needs about the values that the linker supplies.
example [SymbolResolver] (h : symbol? .tprel "tv" = some 0x123456) [Kraken.WellFormedLayout localExec] :
    FragmentSpec localExec (fun _ => True) fun s s' => s'.regs.X0 = s.tpidrEL0 + 0x123456 := by
  intro s _
  kprologue localExec with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) [h]
  rw [UInt64.add_assoc]
  rfl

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

/-! ### Pointer authentication

`testPAC` stands in for the PAC algorithm, and `linux` for a Linux process: instruction TBI in the
lower range, 48-bit addresses in both, both keys enabled. The expected values below come from a
transcription of the Arm ARM pseudocode (`AddPAC`, `Auth`) that does not share code with
`PAuth.addPAC` and `PAuth.authenticate`. -/

private def linux (level : PAuthLevel) : PAuth where
  level
  constPACField := false
  keyA := 0x0123456789abcdeffedcba9876543210
  keyB := 0x0f1e2d3c4b5a69788796a5b4c3d2e1f0
  enableA := true
  enableB := true
  lower := ⟨true, 48⟩
  upper := ⟨false, 48⟩

/-- Runs one instruction from `x30` and `sp` under `pauth`. -/
private def run (op : Operation .W64) (pauth : Option PAuth) (x30 : UInt64) (sp : UInt64 := 0x1000) :
    Effects :=
  letI : Labels := ⟨fun _ => none⟩
  Operation.interp op ⟨0, 4⟩ { regs := { X30 := x30, SP := sp }, pauth }
    (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)

/-- What `run` did: continued at `pc` with `x30`, or raised an exception. -/
private inductive Outcome
  | ok (x30 : UInt64) (pc : Int64)
  | pacFail
  | undefined
  | other
  deriving BEq

private def outcome : Effects → Outcome
  | .done st => .ok st.data.regs.X30 st.pc
  | .pac_fail => .pacFail
  | .invalid_opcode => .undefined
  | _ => .other

/-! Without FEAT_PAuth, the hints are `nop`s. -/

#guard [Operation.BTI none, .BTI (some .C), .BTI (some .J), .BTI (some .JC), .PACISP .A, .PACISP .B,
    .AUTISP .A, .AUTISP .B].all fun op =>
  let s : MachineData := { regs := { X30 := 0xdeadbeef00000000, SP := 0x1000 } }
  match (letI : Labels := ⟨fun _ => none⟩
      Operation.interp (w := .W64) op ⟨0, 4⟩ s (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
  | .done st => st.data == s && st.pc == 4
  | _ => false

/-! With FEAT_PAuth, `paciasp` and `pacibsp` insert the PAC of `x30` and `sp` under key A or B, which
`autiasp` and `autibsp` check and remove. -/

#guard outcome (run (.PACISP .A) (linux .PAuth2) 0x401234) == .ok 0x000e000000401234 4
#guard outcome (run (.PACISP .B) (linux .PAuth2) 0x401234) == .ok 0x0028000000401234 4
#guard outcome (run (.AUTISP .A) (linux .PAuth2) 0x000e000000401234) == .ok 0x401234 4
#guard outcome (run (.AUTISP .B) (linux .PAuth2) 0x0028000000401234) == .ok 0x401234 4

/-! In the upper address range (bit 55 set, here without TBI), the PAC also fills bits 63 to 56. -/

#guard outcome (run (.PACISP .A) (linux .PAuth2) 0xffff800000401234) == .ok 0x5782800000401234 4
#guard outcome (run (.AUTISP .A) (linux .PAuth2) 0x5782800000401234) == .ok 0xffff800000401234 4

/-! Without FEAT_PAuth2, signing a pointer whose extension bits are not all equal inverts bit 54 of its
PAC (`0x0e` becomes `0x4e` in bits 54 to 48). -/

#guard outcome (run (.PACISP .A) (linux .PAuth) 0x0001000000401234) == .ok 0x004e000000401234 4

/-! A disabled key (`SCTLR_EL1.EnIA = 0`) neither signs nor authenticates. -/

#guard outcome (run (.PACISP .A) (some { linux .FPAC with enableA := false }) 0x401234) == .ok 0x401234 4
#guard outcome (run (.AUTISP .A) (some { linux .FPAC with enableA := false }) 0x000e000000401234) ==
  .ok 0x000e000000401234 4

/-! Authenticating with another `sp` than the one signed with fails. Without FEAT_FPAC it writes a
corrupted pointer and continues: FEAT_PAuth puts the error code `key:NOT(key)` in bits 54 and 53,
FEAT_PAuth2 leaves the two PACs XORed in the PAC field. With FEAT_FPAC it raises a PAC Fail
exception. -/

#guard outcome (run (.AUTISP .A) (linux .PAuth) 0x000e000000401234 0x1010) == .ok 0x0020000000401234 4
#guard outcome (run (.AUTISP .B) (linux .PAuth) 0x0028000000401234 0x1010) == .ok 0x0040000000401234 4
#guard outcome (run (.AUTISP .A) (linux .PAuth2) 0x000e000000401234 0x1010) == .ok 0x0076000000401234 4
#guard outcome (run (.AUTISP .A) (linux .FPAC) 0x000e000000401234 0x1010) == .pacFail
#guard outcome (run (.AUTISP .B) (linux .FPACCombine) 0x0028000000401234 0x1010) == .pacFail

/-! Without TBI (the upper range of `linux`), FEAT_PAuth puts the error code in bits 62 and 61. -/

#guard outcome (run (.PACISP .A) (linux .PAuth) 0xffff800000401234) == .ok 0xa8fd800000401234 4
#guard outcome (run (.AUTISP .A) (linux .PAuth) 0xa8fd800000401234 0x1010) == .ok 0xbfff800000401234 4
#guard outcome (run (.PACISP .B) (linux .PAuth) 0xffff800000401234) == .ok 0x12c0800000401234 4
#guard outcome (run (.AUTISP .B) (linux .PAuth) 0x12c0800000401234 0x1010) == .ok 0xdfff800000401234 4

/-- `linux` with other address ranges and FEAT_CONSTPACFIELD. -/
private def ranges (level : PAuthLevel) (constPACField : Bool) (lower upper : PAuthRange) : PAuth :=
  { linux level with constPACField, lower, upper }

/-! Without TBI in either range, bit 63 selects the range that a pointer is signed for, unless
FEAT_PAuth2 and FEAT_CONSTPACFIELD make it bit 55. With 40-bit addresses in the upper range and
48-bit ones in the lower, `0x8000000000401234` gets a PAC in bits 54 to 40 and bit 55 set, or a PAC
in bits 54 to 48 and bit 55 clear. FEAT_CONSTPACFIELD has no effect without FEAT_PAuth2. -/

#guard outcome (run (.PACISP .A) (ranges .PAuth2 false ⟨false, 48⟩ ⟨false, 40⟩) 0x8000000000401234) ==
  .ok 0xc5a96c0000401234 4
#guard outcome (run (.PACISP .A) (ranges .PAuth2 true ⟨false, 48⟩ ⟨false, 40⟩) 0x8000000000401234) ==
  .ok 0x420e000000401234 4
#guard outcome (run (.PACISP .A) (ranges .PAuth false ⟨false, 48⟩ ⟨false, 40⟩) 0x8000000000401234) ==
  .ok 0x05a96c0000401234 4
#guard outcome (run (.PACISP .A) (ranges .PAuth true ⟨false, 48⟩ ⟨false, 40⟩) 0x8000000000401234) ==
  .ok 0x05a96c0000401234 4

/-! Each range has its own bottom PAC bit, here 48 in the lower range and 40 in the upper. -/

#guard outcome (run (.PACISP .A) (ranges .PAuth2 false ⟨true, 48⟩ ⟨false, 40⟩) 0xffffff0000401234) ==
  .ok 0xbad6930000401234 4
#guard outcome (run (.AUTISP .A) (ranges .PAuth2 false ⟨true, 48⟩ ⟨false, 40⟩) 0xbad6930000401234) ==
  .ok 0xffffff0000401234 4
#guard outcome (run (.PACISP .A) (ranges .PAuth2 false ⟨true, 48⟩ ⟨false, 40⟩) 0x401234) ==
  .ok 0x000e000000401234 4

/-! With FEAT_PAuth, `paciasp` then `autiasp` (or the key B pair) with the same `sp` give back a
canonical `x30`. -/

example [Labels] [PACFunction] (s : MachineData) (pa : PAuth) (key : PACKey) (p : Std.Rco Int64)
    (hpa : s.pauth = some pa) (hx30 : pa.Canonical s.regs.X30.toBitVec)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    Operation.interp (.PACISP key) p s (fun s' => Operation.interp (.AUTISP key) p s' next jmp) jmp =
      next s := by
  simp only [Operation.interp, hpa, Reg64s.getRegOrZr, Reg64s.getRegOrSp, RegOrZr.base, RegOrSp.base,
    Reg64s.getRegOrZr64, Reg64s.getRegOrSp64, Reg64s.getXReg, BitVec.take, BitVec.extractLsb'_eq_self,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.setXReg,
    UInt64.toBitVec_ofBitVec, PAuth.auth_sign pa key false hx30, UInt64.ofBitVec_toBitVec]
  cases s
  subst hpa
  rfl

/-! `retaa` and `retab` authenticate `x30` like `autiasp` and `autibsp`, and return to the result,
leaving `x30` signed. -/

#guard outcome (run (.RETA .A) (linux .FPACCombine) 0x000e000000401234) == .ok 0x000e000000401234 0x401234
#guard outcome (run (.RETA .B) (linux .FPACCombine) 0x0028000000401234) == .ok 0x0028000000401234 0x401234

/-! A failed `retaa` raises a PAC Fail exception only with FEAT_FPACCOMBINE. Otherwise it returns to
the corrupted pointer, even with FEAT_FPAC. -/

#guard outcome (run (.RETA .A) (linux .FPACCombine) 0x000e000000401234 0x1010) == .pacFail
#guard outcome (run (.RETA .A) (linux .FPAC) 0x000e000000401234 0x1010) ==
  .ok 0x000e000000401234 0x0076000000401234
#guard outcome (run (.RETA .A) (linux .PAuth) 0x000e000000401234 0x1010) ==
  .ok 0x000e000000401234 0x0020000000401234

/-! `retaa` branches through `AArch64_BranchAddr`, which removes a top-byte tag where TBI applies
(the lower range of `linux`), but not elsewhere (its upper range). -/

#guard outcome (run (.RETA .A) (linux .FPACCombine) 0xab26000000401234) ==
  .ok 0xab26000000401234 0x401234
#guard outcome (run (.RETA .A) (linux .FPACCombine) 0x5782800000401234) ==
  .ok 0x5782800000401234 0xffff800000401234

/-! With key A disabled, `retaa` returns to `x30` itself, after `AArch64_BranchAddr`: an upper-range
address keeps its top byte without TBI, and gets copies of bit 55 there with it. -/

#guard outcome (run (.RETA .A) (some { linux .FPACCombine with enableA := false }) 0xab80000000401234) ==
  .ok 0xab80000000401234 0xab80000000401234
#guard outcome (run (.RETA .A)
    (some { linux .FPACCombine with enableA := false, upper := ⟨true, 48⟩ }) 0xab80000000401234) ==
  .ok 0xab80000000401234 0xff80000000401234

/-! Without FEAT_PAuth, `retaa` and `retab` are undefined. -/

#guard [PACKey.A, .B].all fun key => outcome (run (.RETA key) none 0x401234) == .undefined

/-! With FEAT_PAuth, `paciasp` then `retaa` (or `pacibsp` then `retab`) with the same `sp` returns to
`x30` without its tag, and `x30` keeps its signed value. -/

example [Labels] [PACFunction] (s : MachineData) (pa : PAuth) (key : PACKey) (p : Std.Rco Int64)
    (hpa : s.pauth = some pa) (hx30 : pa.Canonical s.regs.X30.toBitVec)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    Operation.interp (.PACISP key) p s (fun s' => Operation.interp (.RETA key) p s' next jmp) jmp =
      jmp (Int64.ofInt (pa.branchAddr s.regs.X30.toBitVec).signed)
        { s with regs := s.regs.setXReg .X30 (pa.sign key s.regs.X30.toBitVec s.regs.SP.toBitVec) } := by
  simp only [Operation.interp, hpa, Reg64s.getRegOrZr, Reg64s.getRegOrSp, RegOrZr.base, RegOrSp.base,
    Reg64s.getRegOrZr64, Reg64s.getRegOrSp64, Reg64s.getXReg, BitVec.take, BitVec.extractLsb'_eq_self,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.setXReg,
    UInt64.toBitVec_ofBitVec, PAuth.auth_sign pa key true hx30]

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
