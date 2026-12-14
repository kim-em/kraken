module

public import Kraken.X64.PrintIntel

public section
/-!
# AT&T printer
Prints Kraken x64 syntax in the AT&T dialect accepted by `Kraken.X64.Parser.parse`.
The intended property is `parse (toATT p) = .ok p` for every program `p` that `parse`
can produce (see `PrintATTTests.lean`). Values outside the parser's image (e.g. `ConstExpr`
arithmetic) are still printed, but won't round-trip.

Mnemonics carry a width suffix whenever the operands may not determine the width
(immediates, memory), and are unsuffixed when a register operand always does.
-/
namespace Kraken.X64.ATT

def suffix : Width → String | .W8 => "b" | .W16 => "w" | .W32 => "l" | .W64 => "q"

def reg {w} (r : Reg w) : String := "%" ++ r.toStr

def avxReg {w} (r : AvxReg w) : String := "%" ++ toString r

def const : ConstExpr → String
  | .label l => l
  | .sym m l => s!"{l}@{m}"
  | .int64 i => toString i
  | .add a b => s!"{const a}+{const b}"
  | .sub a b => s!"{const a}-{const b}"
  | .before_current_instruction => "."
  | e => toString e

def addr (aw : Width) (a : AddrExpr) : String :=
  let disp := match a.base, a.disp with
    | some .rip, .sub e .after_current_instruction => const e
    | _, .int64 0 => ""
    | _, d => const d
  let base := match a.base with
    | some (.reg r) => reg (.low r aw)
    | some .rip => if aw == Width.W32 then "%eip" else "%rip"
    | none => ""
  let idx := match a.idx with
    | some ⟨r, s⟩ => s!",{reg (.low r aw)},{s.bytes}"
    | none => ""
  let seg := match a.seg with
    | some sg => s!"%{sg}:"
    | none => ""
  -- Without registers, the displacement alone is an absolute address.
  seg ++ if a.base.isNone && a.idx.isNone then const a.disp else s!"{disp}({base}{idx})"

def rm {w} (aw : Width) : RegOrMem w → String
  | .reg r => reg r
  | .mem a => addr aw a

def avxRm {w} (aw : Width) : AvxRegOrMem w → String
  | .avx r => avxReg r
  | .mem a => addr aw a

def operand {w} (aw : Width) : Operand w → String
  | .regOrMem x => rm aw x
  | .imm e => "$" ++ const e

def count : ShiftCountExpr → String
  | .cl => "%cl"
  | .imm8 e => "$" ++ const e

/-- A branch `mn` (`jmp` or `call`) to `t`; indirect targets take a `*`. -/
def branch (mn : String) (aw : Width) : RelRegOrMem → String
  | .rel (.sub e .after_current_instruction) => s!"{mn} {const e}"
  | .rel e => relBranch mn e const
  | .reg r => s!"{mn} *{reg r}"
  | .mem a => s!"{mn} *{addr aw a}"

def operation {w} (aw : Width) (op : Operation w) : String :=
  let s := suffix w
  let one (mn a : String) := s!"{mn}{s} {a}"
  let two (mn a b : String) := s!"{mn}{s} {a}, {b}"
  match op with
  | .mov d x => two "mov" (operand aw x) (rm aw d)
  -- A memory source needs the suffixed form (`movsbl`, `movzwq`, `movslq`, ...) for its width.
  | .movsx (w' := w') d x@(.mem _) => s!"movs{suffix w'}{s} {rm aw x}, {rm aw d}"
  | .movzx (w' := w') d x@(.mem _) => s!"movz{suffix w'}{s} {rm aw x}, {rm aw d}"
  | .movsx d x => s!"movsx {rm aw x}, {rm aw d}"
  | .movzx d x => s!"movzx {rm aw x}, {rm aw d}"
  | .push x => one "push" (operand aw x)
  | .pop d => one "pop" (rm aw d)
  -- The 8-bit forms have no encoding; their spellings are rejected by GNU as.
  | .cbw => match w with | .W8 => "cbwb" | .W16 => "cbtw" | .W32 => "cwtl" | .W64 => "cltq"
  | .cwd => match w with | .W8 => "cwdb" | .W16 => "cwtd" | .W32 => "cltd" | .W64 => "cqto"
  | .leave => if w == .W64 then "leave" else s!"leave{s}"
  | .movs rep => s!"{stringPrefix aw rep}movs{s}"
  | .stos rep => s!"{stringPrefix aw rep}stos{s}"
  | .setcc cc d => s!"set{cc} {rm aw d}"
  | .cmovcc cc d x => s!"cmov{cc} {rm aw x}, {reg d}"
  | .lea d a => s!"lea {addr aw a}, {reg d}"
  | .add d x => two "add" (operand aw x) (rm aw d)
  | .adc d x => two "adc" (operand aw x) (rm aw d)
  | .adcx d x => s!"adcx {rm aw x}, {reg d}"
  | .adox d x => s!"adox {rm aw x}, {reg d}"
  | .inc d => one "inc" (rm aw d)
  | .dec d => one "dec" (rm aw d)
  | .neg d => one "neg" (rm aw d)
  | .sub d x => two "sub" (operand aw x) (rm aw d)
  | .sbb d x => two "sbb" (operand aw x) (rm aw d)
  | .cmp a b => two "cmp" (operand aw b) (rm aw a)
  | .mul x => one "mul" (rm aw x)
  | .mulx hi lo x => s!"mulx {rm aw x}, {reg lo}, {reg hi}"
  | .imul1 x => one "imul" (rm aw x)
  | .imul none a b => two "imul" (operand aw b) (rm aw a)
  | .imul (some d) a b => s!"imul{s} {operand aw b}, {rm aw a}, {rm aw d}"
  | .div x => one "div" (rm aw x)
  | .idiv x => one "idiv" (rm aw x)
  | .test a b => two "test" (operand aw b) (rm aw a)
  | .and d x => two "and" (operand aw x) (rm aw d)
  | .not d => one "not" (rm aw d)
  | .or d x => two "or" (operand aw x) (rm aw d)
  | .xor d x => two "xor" (operand aw x) (rm aw d)
  | .shl d c => two "shl" (count c) (rm aw d)
  | .shr d c => two "shr" (count c) (rm aw d)
  | .sar d c => two "sar" (count c) (rm aw d)
  | .shld d x c => s!"shld {count c}, {reg x}, {rm aw d}"
  | .shrd d x c => s!"shrd {count c}, {reg x}, {rm aw d}"
  | .rol d c => two "rol" (count c) (rm aw d)
  | .ror d c => two "ror" (count c) (rm aw d)
  | .rcl d c => two "rcl" (count c) (rm aw d)
  | .rcr d c => two "rcr" (count c) (rm aw d)
  | .bswap d => s!"bswap {reg d}"
  | .tzcnt d x => s!"tzcnt {rm aw x}, {reg d}"
  | .lzcnt d x => s!"lzcnt {rm aw x}, {reg d}"
  | .bsf d x => s!"bsf {rm aw x}, {reg d}"
  | .bsr d x => s!"bsr {rm aw x}, {reg d}"
  | .popcnt d x => s!"popcnt {rm aw x}, {reg d}"
  | .bt d x => two "bt" (operand aw x) (rm aw d)
  | .bts d x => two "bts" (operand aw x) (rm aw d)
  | .btr d x => two "btr" (operand aw x) (rm aw d)
  | .btc d x => two "btc" (operand aw x) (rm aw d)
  | .xchg d x => two "xchg" (reg x) (rm aw d)
  | .xadd d x => two "xadd" (reg x) (rm aw d)
  | .cmpxchg d x => two "cmpxchg" (reg x) (rm aw d)
  | .cmpxchg16b a => s!"cmpxchg16b {addr aw a}"
  | .rorx d x imm => s!"rorx ${const imm}, {rm aw x}, {reg d}"
  | .shlx d x c => s!"shlx {reg c}, {rm aw x}, {reg d}"
  | .shrx d x c => s!"shrx {reg c}, {rm aw x}, {reg d}"
  | .sarx d x c => s!"sarx {reg c}, {rm aw x}, {reg d}"
  | .cld => "cld"
  | .std => "std"
  | .jcc cc l => s!"j{cc} {l}"
  | .jrcxz l => match aw with | .W16 => s!"jcxz {l}" | .W32 => s!"jecxz {l}" | _ => s!"jrcxz {l}"
  | .jmp t nt => notrackPrefix nt ++ branch "jmp" aw t
  | .call t nt => notrackPrefix nt ++ branch "call" aw t
  | .ret => "ret"
  | .ud2 => "ud2"
  | .hlt => "hlt"
  | .endbr64 => "endbr64"
  | .nop 1 => "nop"
  -- The SDM's recommended multi-byte NOPs (Vol. 2B, NOP), with pseudo-prefixes for their displacement
  -- sizes. Other lengths have no single-instruction form.
  | .nop 2 => "data16 nop"
  | .nop 3 => "nopl (%rax)"
  | .nop 4 => "{disp8} nopl 0(%rax)"
  | .nop 5 => "{disp8} nopl 0(%rax,%rax,1)"
  | .nop 6 => "{disp8} nopw 0(%rax,%rax,1)"
  | .nop 7 => "{disp32} nopl 0(%rax)"
  | .nop 8 => "{disp32} nopl 0(%rax,%rax,1)"
  | .nop 9 => "{disp32} nopw 0(%rax,%rax,1)"
  | .nop n => s!"nop {n}"
  | .nopalign a none => s!".align {a}"
  | .nopalign a (some p) => s!".align {a}, {p}"
  | .prefetch h a => s!"prefetch{h} {addr aw a}"
  | .mfence => "mfence"

def avxOperation {w} (aw : Width) (op : AvxOperation w) : String :=
  let two (mn : String) {w} (d x : AvxRegOrMem w) := s!"{mn} {avxRm aw x}, {avxRm aw d}"
  let scalar (mn : String) (d : AvxReg .W128) (x : AvxRegOrMem .W128) := s!"{mn} {avxRm aw x}, {avxReg d}"
  let fma (mn : String) (d a : AvxReg .W128) (x : AvxRegOrMem .W128) :=
    s!"{mn} {avxRm aw x}, {avxReg a}, {avxReg d}"
  -- A memory source does not determine the width of the integer.
  let intSuffix {n} : RegOrMem n → String | .reg _ => "" | .mem _ => suffix n
  match op with
  | .movups d x => two "movups" d x
  | .vmovups d x => two "vmovups" d x
  | .movaps d x => two "movaps" d x
  | .vmovaps d x => two "vmovaps" d x
  | .movapd d x => two "movapd" d x
  | .vmovdqa d x => two "vmovdqa" d x
  | .subps d x => two "subps" d x
  | .addps d x => two "addps" d x
  | .andps d x => two "andps" d x
  | .andpd d x => two "andpd" d x
  | .andnps d x => two "andnps" d x
  | .andnpd d x => two "andnpd" d x
  | .orps d x => two "orps" d x
  | .orpd d x => two "orpd" d x
  | .xorps d x => two "xorps" d x
  | .xorpd d x => two "xorpd" d x
  | .movdqu d x => two "movdqu" d x
  | .movdqa d x => two "movdqa" d x
  | .paddd d x => two "paddd" d x
  | .pand d x => two "pand" d x
  | .pandn d x => two "pandn" d x
  | .por d x => two "por" d x
  | .pxor d x => two "pxor" d x
  | .pshufb d x => two "pshufb" d x
  | .pshufd d x i => s!"pshufd ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .palignr d x i => s!"palignr ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .pblendw d x i => s!"pblendw ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .movIn n d x => s!"{movName n} {rm aw x}, {avxReg d}"
  | .movOut n d x => s!"{movName n} {avxReg x}, {rm aw d}"
  | .movq d x => s!"movq {avxReg x}, {avxReg d}"
  | .movss d x => two "movss" d x
  | .movsd d x => two "movsd" d x
  | .addss d x => scalar "addss" d x
  | .addsd d x => scalar "addsd" d x
  | .subss d x => scalar "subss" d x
  | .subsd d x => scalar "subsd" d x
  | .mulss d x => scalar "mulss" d x
  | .mulsd d x => scalar "mulsd" d x
  | .divss d x => scalar "divss" d x
  | .divsd d x => scalar "divsd" d x
  | .sqrtss d x => scalar "sqrtss" d x
  | .sqrtsd d x => scalar "sqrtsd" d x
  | .minss d x => scalar "minss" d x
  | .minsd d x => scalar "minsd" d x
  | .maxss d x => scalar "maxss" d x
  | .maxsd d x => scalar "maxsd" d x
  | .cvtss2sd d x => scalar "cvtss2sd" d x
  | .cvtsd2ss d x => scalar "cvtsd2ss" d x
  | .ucomiss a b => scalar "ucomiss" a b
  | .ucomisd a b => scalar "ucomisd" a b
  | .comiss a b => scalar "comiss" a b
  | .comisd a b => scalar "comisd" a b
  | .cvtsi2ss _ d x => s!"cvtsi2ss{intSuffix x} {rm aw x}, {avxReg d}"
  | .cvtsi2sd _ d x => s!"cvtsi2sd{intSuffix x} {rm aw x}, {avxReg d}"
  | .cvttss2si _ d x => s!"cvttss2si {avxRm aw x}, {reg d}"
  | .cvttsd2si _ d x => s!"cvttsd2si {avxRm aw x}, {reg d}"
  | .vmovdqu d x => two "vmovdqu" d x
  | .vmovIn n d x => s!"{vmovName n} {rm aw x}, {avxReg d}"
  | .vmovOut n d x => s!"{vmovName n} {avxReg x}, {rm aw d}"
  | .vmovq d x => s!"vmovq {avxReg x}, {avxReg d}"
  | .vzeroupper => "vzeroupper"
  | .vfmadd132ss d a x => fma "vfmadd132ss" d a x
  | .vfmadd132sd d a x => fma "vfmadd132sd" d a x
  | .vfmadd213ss d a x => fma "vfmadd213ss" d a x
  | .vfmadd213sd d a x => fma "vfmadd213sd" d a x
  | .vfmadd231ss d a x => fma "vfmadd231ss" d a x
  | .vfmadd231sd d a x => fma "vfmadd231sd" d a x
  | .vfmsub132ss d a x => fma "vfmsub132ss" d a x
  | .vfmsub132sd d a x => fma "vfmsub132sd" d a x
  | .vfmsub213ss d a x => fma "vfmsub213ss" d a x
  | .vfmsub213sd d a x => fma "vfmsub213sd" d a x
  | .vfmsub231ss d a x => fma "vfmsub231ss" d a x
  | .vfmsub231sd d a x => fma "vfmsub231sd" d a x
  | .vfnmadd132ss d a x => fma "vfnmadd132ss" d a x
  | .vfnmadd132sd d a x => fma "vfnmadd132sd" d a x
  | .vfnmadd213ss d a x => fma "vfnmadd213ss" d a x
  | .vfnmadd213sd d a x => fma "vfnmadd213sd" d a x
  | .vfnmadd231ss d a x => fma "vfnmadd231ss" d a x
  | .vfnmadd231sd d a x => fma "vfnmadd231sd" d a x
  | .vfnmsub132ss d a x => fma "vfnmsub132ss" d a x
  | .vfnmsub132sd d a x => fma "vfnmsub132sd" d a x
  | .vfnmsub213ss d a x => fma "vfnmsub213ss" d a x
  | .vfnmsub213sd d a x => fma "vfnmsub213sd" d a x
  | .vfnmsub231ss d a x => fma "vfnmsub231ss" d a x
  | .vfnmsub231sd d a x => fma "vfnmsub231sd" d a x
  | .sha256rnds2 d x => s!"sha256rnds2 %xmm0, {avxRm aw x}, {avxRm aw d}"
  | .sha256msg1 d x => two "sha256msg1" d x
  | .sha256msg2 d x => two "sha256msg2" d x
  | .vmovdqu32 d x => two "vmovdqu32" d x
  | .vmovdqa32 d x => two "vmovdqa32" d x
  | .vpaddd d a b => s!"vpaddd {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vprord d x i => s!"vprord ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vpsrld d x i => s!"vpsrld ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vpternlogd d b c i => s!"vpternlogd ${const i}, {avxRm aw c}, {avxRm aw b}, {avxRm aw d}"
  | .vpshufb d a b => s!"vpshufb {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vshufps d a b i => s!"vshufps ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpermi2q d a b => s!"vpermi2q {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpermi2d d a b => s!"vpermi2d {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vinserti64x4 d a b i => s!"vinserti64x4 ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"

def instr : Instr → String
  | .regular aw _ op lock => (if lock then "lock " else "") ++ addr32Prefix aw (operation aw op) (operation .W64 op)
  | .avx aw _ op => addr32Prefix aw (avxOperation aw op) (avxOperation .W64 op)

def directive : _root_.Directive → String
  | .instr i => instr i
  | .label l => s!"{l}:"
  | d@(.byteArray _) => toString d
  | .word n e => s!"{dataWordDirective n} {const e}"

end Kraken.X64.ATT

/-- Print a program in AT&T syntax, one directive per line. -/
def Kraken.X64.toATT (p : _root_.Program) : String :=
  "\n".intercalate (p.map ATT.directive)
