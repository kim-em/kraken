module

import Kraken.SeparationTactics
import Kraken.Tactics
public import Kraken.X64.OmniSemantics
import Kraken.X64.Parser
public import Kraken.X64.Sep

open Kraken (WellFormedLayout)
open Kraken.X64.Parser

/-!
# Code linked against a symbol resolver

Specifications about `Executable.withResolver`, under hypotheses about the resolver. `kstep`
rewrites `symbol! m l` with a hypothesis `symbol? m l = some a`.
-/

public section

namespace Examples.X64.Linked

/-- Load `foo` through its GOT slot. -/
def gotLoad : Program := ⸨prog|
  movq foo@GOTPCREL(%rip), %rax
  movq (%rax), %rax⸩

theorem gotLoad_correct [WellFormedLayout gotLoad] (R : SymbolResolver) (slot : Int64)
    (hslot : R.symbol? .got "foo" = some slot) (foo v : UInt64) (Rest : DataMem → Prop) :
    LinkedFragmentSpec R gotLoad
      (fun s => s.dmem =⋆ Eq (foo.At slot.toBitVec) ⋆ Eq (v.At foo.toBitVec) ⋆ Rest)
      (fun _ s' => s'.regs.rax = v) := by
  intro s h_mem
  have h_addr (X Y : Int64) :
      (BitVec.ofInt 64 X.toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Y - X).toInt).setWidth 64 =
        Y.toBitVec := by
    grind
  have h_ptr (x : UInt64) :
      (BitVec.ofInt 64 (BitVec.ofNat 64 (BitVec.ofInt 64 (Int.ofBytes x.toBytes)).toNat).toInt +
        BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 0)).setWidth 64 = x.toBitVec := by
    simp [UInt64.toBytes, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  kprologue gotLoad with s
  sym =>
  kstep
  case h_mem =>
    tactic =>
      dsimp only
      rw [h_addr]
      ecancel
  case h_len => exact UInt64.toBytes_length _
  kstep
  case h_mem =>
    tactic =>
      dsimp only
      rw [h_ptr]
      ecancel
  case h_len => exact UInt64.toBytes_length _
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp [UInt64.toBytes, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

/-- Call `foo` through its PLT entry. -/
def pltCall : Program := ⸨prog| call foo@PLT⸩

theorem pltCall_correct [layout : WellFormedLayout pltCall] (R : SymbolResolver) (target : Int64)
    (hplt : R.symbol? .plt "foo" = some target) (s : MachineData) (stack : List UInt8)
    (h_len : stack.length = 8) (Rest : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (stack.At (s.regs.rsp.toBitVec - 8#64)) ⋆ Rest) :
    Eventually (step1 (pltCall.toExecutable.withResolver R))
      (fun st => st.pc = target ∧ st.data.regs.rsp = s.regs.rsp - 8) ⟨s, layout.start⟩ := by
  kprologue pltCall with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true })

end Examples.X64.Linked
