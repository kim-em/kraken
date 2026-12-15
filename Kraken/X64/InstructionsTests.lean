module

import Kraken.X64.Instructions
import Kraken.X64.Parser

open Kraken.X64.Parser

def classesProgram : Program := ⸨prog|
f:
  addss %xmm0, %xmm0
  sqrtss %xmm1, %xmm0
  divl %ecx
  movss .LC(%rip), %xmm2
  movl %eax, (%rdi)
  leaq 8(%rdi), %rax
  call f
  ret
.LC:
⸩ ++ [.byteArray ⟨#[0, 0, 128, 63]⟩]

-- The labels and the data are not instructions.
example : classesProgram.instructions.length = 8 := by decide

example : classesProgram.instructions.map Instr.isSquareRoot =
    [false, true, false, false, false, false, false, false] := by decide
example : classesProgram.instructions.map Instr.isDivision =
    [false, false, true, false, false, false, false, false] := by decide
example : classesProgram.instructions.map Instr.isCall =
    [false, false, false, false, false, false, true, false] := by decide
example : classesProgram.instructions.map Instr.isRet =
    [false, false, false, false, false, false, false, true] := by decide
-- A load, a store, the call and the `ret` access memory; `lea` names an address only.
example : classesProgram.instructions.map Instr.accessesMemory =
    [false, false, false, true, true, false, true, true] := by decide
