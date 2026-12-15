module

public import Kraken.X64.Syntax

/-!
# Classes of instructions

Boolean predicates on `Instr`, for stating what a program may contain: whether an instruction is
a division, a square root, a call or a `ret`, and whether it accesses memory. They are Boolean, so
that `decide` evaluates them on a literal program; `Program.instructions` lists a program's
instructions.
-/

@[expose] public section

/-- The instructions of a program, in order (its labels and data left out). -/
def Program.instructions (p : Program) : List Instr :=
  p.filterMap fun
    | .instr i => some i
    | _ => none

/-- A general-purpose operand that is a memory reference. -/
def RegOrMem.isMem {w : Width} : RegOrMem w → Bool
  | .mem _ => true
  | .reg _ => false

/-- An operand that is a memory reference. -/
def Operand.isMem {w : Width} : Operand w → Bool
  | .regOrMem m => m.isMem
  | .imm _ => false

/-- An xmm, ymm or zmm operand that is a memory reference. -/
def AvxRegOrMem.isMem {w : AvxWidth} : AvxRegOrMem w → Bool
  | .mem _ => true
  | .avx _ => false

/-- The operation accesses memory: it has a memory operand (`lea` and `nop` compute or name an
address but access nothing), or it reads or writes the stack or a string implicitly (`push`,
`pop`, `call`, `ret`, `movs`, `stos`). -/
def Operation.accessesMemory {w : Width} : Operation w → Bool
  | .mov d s | .add d s | .adc d s | .sub d s | .sbb d s | .and d s | .or d s | .xor d s
  | .btc d s | .cmp d s | .test d s => d.isMem || s.isMem
  | .movsx d s | .movzx d s => d.isMem || s.isMem
  | .setcc _ d | .not d | .inc d | .dec d | .neg d => d.isMem
  | .cmovcc _ _ s | .adcx _ s | .adox _ s | .mulx _ _ s | .tzcnt _ s | .lzcnt _ s | .bsf _ s
  | .bsr _ s | .popcnt _ s | .rorx _ s _ | .shlx _ s _ | .shrx _ s _ | .sarx _ s _ => s.isMem
  | .mul s | .imul1 s | .div s | .idiv s => s.isMem
  | .imul d a b => (d.map RegOrMem.isMem).getD false || a.isMem || b.isMem
  | .shl d _ | .shr d _ | .sar d _ | .rol d _ | .ror d _ | .rcl d _ | .rcr d _
  | .shld d _ _ | .shrd d _ _ | .xchg d _ => d.isMem
  | .push _ | .pop _ | .call _ | .ret | .movs _ | .stos _ | .jmp (.mem _) | .prefetch _ _ => true
  | .jmp _ | .jcc _ _ | .jrcxz _ | .lea _ _ | .bswap _ | .cld | .std | .nop _ | .nopalign _ _ =>
    false

/-- The operation has a memory operand. (No vector operation accesses memory implicitly.) -/
def AvxOperation.accessesMemory {w : AvxWidth} : AvxOperation w → Bool
  | .movups d s | .vmovups d s | .movaps d s | .vmovaps d s | .movapd d s | .vmovdqa d s
  | .subps d s | .addps d s | .movdqu d s | .movdqa d s | .paddd d s | .pshufb d s
  | .vmovdqu d s | .vmovdqu32 d s | .vmovdqa32 d s
  | .andps d s | .andpd d s | .andnps d s | .andnpd d s | .orps d s | .orpd d s | .xorps d s
  | .xorpd d s | .pand d s | .pandn d s | .por d s | .pxor d s
  | .pshufd d s _ | .palignr d s _ | .pblendw d s _ | .vprord d s _ | .vpsrld d s _ =>
    d.isMem || s.isMem
  | .movss d s | .movsd d s | .sha256rnds2 d s | .sha256msg1 d s | .sha256msg2 d s =>
    d.isMem || s.isMem
  | .vpaddd d a b | .vpshufb d a b | .vpermi2q d a b | .vpermi2d d a b | .vpternlogd d a b _
  | .vshufps d a b _ => d.isMem || a.isMem || b.isMem
  | .vinserti64x4 d a b _ => d.isMem || a.isMem || b.isMem
  | .movIn _ _ s | .vmovIn _ _ s | .cvtsi2ss _ _ s | .cvtsi2sd _ _ s => s.isMem
  | .movOut _ d _ | .vmovOut _ d _ => d.isMem
  | .addss _ s | .addsd _ s | .subss _ s | .subsd _ s | .mulss _ s | .mulsd _ s | .divss _ s
  | .divsd _ s | .sqrtss _ s | .sqrtsd _ s | .minss _ s | .minsd _ s | .maxss _ s | .maxsd _ s
  | .cvtss2sd _ s | .cvtsd2ss _ s | .ucomiss _ s | .ucomisd _ s | .comiss _ s | .comisd _ s
  | .cvttss2si _ _ s | .cvttsd2si _ _ s => s.isMem
  | .movq _ _ | .vmovq _ _ | .vzeroupper => false

namespace Instr

/-- The instruction accesses memory: it has a memory operand, or it reads or writes the stack or
a string implicitly (`push`, `pop`, `call`, `ret`, `movs`, `stos`). `lea` and `nop` name an
address but access nothing. -/
def accessesMemory : Instr → Bool
  | .regular _ _ o => o.accessesMemory
  | .avx _ _ o => o.accessesMemory

/-- The instruction is a division: the integer `div` and `idiv`, and the scalar `divss` and
`divsd`. -/
def isDivision : Instr → Bool
  | .regular _ _ (.div _) | .regular _ _ (.idiv _) => true
  | .avx _ _ (.divss _ _) | .avx _ _ (.divsd _ _) => true
  | _ => false

/-- The instruction is a square root: the scalar `sqrtss` and `sqrtsd`. -/
def isSquareRoot : Instr → Bool
  | .avx _ _ (.sqrtss _ _) | .avx _ _ (.sqrtsd _ _) => true
  | _ => false

/-- The instruction is a `call`. -/
def isCall : Instr → Bool
  | .regular _ _ (.call _) => true
  | _ => false

/-- The instruction is a `ret`. -/
def isRet : Instr → Bool
  | .regular _ _ .ret => true
  | _ => false

end Instr
