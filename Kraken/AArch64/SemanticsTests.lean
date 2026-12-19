module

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
