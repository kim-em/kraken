module

import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Kraken.X64.SysV

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Kraken.X64.SysV

-- Returns 1 if `rdi = 1`, and otherwise jumps to the external label `fallback`. The `jmp` to `ok`
-- tests that internal labels still resolve.
private def guardProgram : Program := ⸨prog|
guard:
  cmpq $1, %rdi
  jne fallback
  jmp ok
  movq $2, %rax
ok:
  movq %rdi, %rax
  ret⸩

-- `kstep` steps `step1With`, resolving `fallback` to its bound address `fb` and `ok` to its address
-- in the program.
example [WellFormedLayout guardProgram] (R : Mem 64 → Prop) (ra fb : Int64) :
    CallSpec2 guardProgram "guard" ra (fun t => SysV.Call 0 R ra t)
      (fun t s => SysV.Ret 0 R ra t s ∧ RetU64 s 1)
      "fallback" fb (fun t s => s.regs = t.regs ∧ s.dmem = t.dmem) := by
  rw [CallSpec2, Kraken.CallSpec2.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  rename_i v _
  by_cases hv : (!v == BitVec.zero 64) = true
  · simp only [hv, ↓reduceIte]
    exact .done _ (.inr ⟨rfl, rfl, rfl⟩)
  simp only [hv, Bool.false_eq_true, ↓reduceIte]
  have hrdi : t.regs.rdi.toBitVec = 1 := by
    simp (config := { zetaDelta := true }) at hv
    bv_omega
  sym => kstep; tactic =>
  refine .done _ (.inl ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩)
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · exact hrdi

-- Returns 1; it does not use `fallback`.
private def retOneProgram : Program := ⸨prog|
ret_one:
  movq $1, %rax
  ret⸩

private theorem retOne_spec [WellFormedLayout retOneProgram] (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec retOneProgram "ret_one" ra (fun t => SysV.Call 0 R ra t)
      (fun t s => SysV.Ret 0 R ra t s ∧ RetU64 s 1) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine .done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, rfl⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)

-- Conservativity: for a program that does not use the external label, a `CallSpec2` whose second
-- exit is `False` is its `CallSpec`.
example [WellFormedLayout retOneProgram] (R : Mem 64 → Prop) (ra fb : Int64) :
    CallSpec2 retOneProgram "ret_one" ra (fun t => SysV.Call 0 R ra t)
      (fun t s => SysV.Ret 0 R ra t s ∧ RetU64 s 1) "fallback" fb (fun _ _ => False) :=
  (CallSpec2.false_iff (by decide)).mpr (retOne_spec R ra)

-- The conservativity premise fails for `guardProgram`, which jumps to `fallback`.
example : "fallback" ∈ guardProgram.usedLabels := by decide

-- Jumps to `elsewhere`, a label neither defined nor bound.
private def danglingProgram : Program := ⸨prog| jmp elsewhere⸩

-- External labels that the program does not use change nothing, even if it uses an unbound label.
example [Kraken.Layout danglingProgram] (fb : Int64) :
    Executable.stepWith [("fallback", fb)] danglingProgram.toExecutable =
      Executable.step danglingProgram.toExecutable :=
  Executable.stepWith_eq_step (by simp only [List.map_cons, List.map_nil]; decide)

-- With no external labels, `step1With` is `step1`.
example : step1With [] = step1 := by
  funext e s post
  rw [step1With, step1, Executable.stepWith_nil]
