module

import Kraken.Tactics
import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Parser

open Kraken (Layout WellFormedLayout)
open Kraken.AArch64 Kraken.AArch64.Parser

def jumpProgram : Program := ⸨prog|
  mov x0, #1
  b done
  mov x0, #99
done:
  mov x0, #42
⸩
def otherProgram : Program := ⸨prog| mov x1, #7 ⸩
def danglingProgram : Program := ⸨prog| b elsewhere ⸩

-- `usedLabels` collects the labels a program refers to, not the ones it defines.
example : jumpProgram.usedLabels = ["done"] := rfl

-- A program that branches to a label it does not define has an unbound label.
example : ¬ danglingProgram.usedLabels ⊆ Kraken.Program.labels danglingProgram := by decide

-- A proof about a program with no unbound labels lifts to that program followed by more code.
example [layout : WellFormedLayout (jumpProgram ++ otherProgram)] (s : MachineData) :
    Eventually (step1 (jumpProgram ++ otherProgram).toExecutable)
      (fun s' => s'.1.regs.X0 = 42) ⟨s, layout.start⟩ := by
  refine Eventually.append_left jumpProgram otherProgram (by decide) _ _ ?_
  letI := layout.take jumpProgram
  kprologue jumpProgram with s
  sym => kstep; tactic =>
  exact .done _ rfl

-- A proof about a program with no unbound labels lifts to that program preceded by more code.
example [layout : WellFormedLayout (otherProgram ++ jumpProgram)] (s : MachineData) :
    Eventually (step1 (otherProgram ++ jumpProgram).toExecutable)
      (fun s' => s'.1.regs.X0 = 42) ⟨s, (layout.drop otherProgram).start⟩ := by
  refine Eventually.append_right otherProgram jumpProgram (by decide) _ _ ?_
  letI := layout.drop otherProgram
  kprologue jumpProgram with s
  sym => kstep; tactic =>
  exact .done _ rfl

def gotProgram : Program := ⸨prog| adrp x0, :got:foo ⸩

-- A proof about linked code lifts to the linked program followed by more code.
example [layout : WellFormedLayout (gotProgram ++ otherProgram)] (R : SymbolResolver) (slot : Int64)
    (hslot : R.symbol? .got "foo" = some slot) (s : MachineData) :
    Eventually (step1 (Executable.withResolver (gotProgram ++ otherProgram).toExecutable R))
      (fun s' => s'.1.regs.X0.toBitVec = slot.toBitVec &&& ~~~0xFFF#64) ⟨s, layout.start⟩ := by
  refine Eventually.append_left_withResolver R gotProgram otherProgram (by decide) _ _ ?_
  letI := layout.take gotProgram
  kprologue gotProgram with s
  sym => kstep; tactic =>
  exact .done _ (by simp (config := { zetaDelta := true }) [hslot, BitVec.and_assoc])

example : Program.usedLabels ⸨prog| prfm plil1keep, [x0, :lo12:sym] ⸩ = ["sym"] := rfl
-- A symbol with a modifier is resolved by the `SymbolResolver`, not the program layout, so it is not used.
example : Program.usedLabels ⸨prog|
    adrp x0, :tlsdesc:tv
    add x0, x0, :tlsdesc_lo12:tv
    .tlsdesccall tv
    blr x1 ⸩ = [] := rfl
example : Program.usedLabels ⸨prog| prfm pldl1keep, [sp, #64] ⸩ = [] := rfl
