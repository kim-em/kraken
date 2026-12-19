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
