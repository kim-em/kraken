module

/-
  Round-trip tests for the AT&T printer: `parse (toATT p) = .ok p` for programs
  `p` produced by `parse`.
-/

import Kraken.X64.Parser
meta import Kraken.X64.Parser
import Kraken.X64.PrintATT
meta import Kraken.X64.PrintATT
import Kraken.X64.Semantics
meta import Kraken.X64.Semantics

open Lean Meta Kraken.X64 Kraken.X64.Parser Kraken.Parser

/-- `s` parses, and printing the result then re-parsing gives the same program. -/
def roundtrips (s : String) : MetaM Bool := do
  let p ← Meta.parse s
  let p' ← Meta.parse (toATT p)
  return p' == p

/-- clang `-O2` output for `switch (x) { case 0: return 10; case 1: return 20; case 2: return 30;
default: return 0; }`, with its jump table behind the code. -/
def jumpTable : String :=
  "sel:\n  cmpl $2, %edi\n  ja .Ldefault\n  movl %edi, %eax\n  leaq .LJTI0_0(%rip), %rcx\n  movslq (%rcx,%rax,4), %rax\n  addq %rcx, %rax\n  jmp %rax\n.Lcase0:\n  movl $10, %eax\n  ret\n.Lcase1:\n  movl $20, %eax\n  ret\n.Lcase2:\n  movl $30, %eax\n  ret\n.Ldefault:\n  xorl %eax, %eax\n  ret\n  .align 4\n.LJTI0_0:\n  .long .Lcase0 - .LJTI0_0\n  .long .Lcase1 - .LJTI0_0\n  .long .Lcase2 - .LJTI0_0\n"

/-- One line per `Operation`/`AvxOperation` constructor and operand form. -/
def corpus : List String := [
  -- data movement, all widths and operand kinds
  "movq $42, %rax", "movl $-1, %r9d", "movw %ax, %r15w", "movb %ah, %sil",
  "movabsq $0xFFFFFFFFFFFFFFFF, %rdx", "movq $-9223372036854775808, %rdx",
  "movq sym, %rax", "movq $sym+8, %rax", "movq sym-4(%rax), %rcx", "addq 16, %rax", "pushq sym",
  "movq 8(%rsp), %rax", "movq %rax, -16(%rbp,%rcx,8)",
  "movb $1, (%eax)", "movl %eax, 4(%r8d,%r9d,2)", "movq (%rax,%rbx), %rcx",
  "movq 8(%rip), %rax", "movq 8(%eip), %rax", "leal sym(%eip), %ecx", "addr32 movq 16, %rax",
  "addr32 addl $1, sym", "addr32 vmovups 16, %xmm0", "addr32 prefetcht0 sym", "movsx %al, %ecx", "movzx %bx, %rdx", "movsbq %al, %rax",
  "movzwl %cx, %edx", "movsbl (%rsp), %ecx", "movzwq 8(%rax), %rdx", "movslq (%rax), %rbx",
  "movsxd %eax, %rbx", "pushq %rbx", "pushq $7", "pushw (%rsp)", "popq %rax", "popq 8(%rsp)",
  "leave", "leavew",
  "sete %al", "setnz 3(%rsp)", "setb %dh", "setae %bl", "seta %cl", "setbe %al",
  "setl %al", "setle %al", "seto %al", "setno %al", "sets %al", "setns %al",
  "setp %al", "setnp %al", "setge %al", "setg %al",
  "cmovz %rax, %rbx", "cmovl (%rsp), %ecx", "cmovge %rax, %rbx", "cmovg (%rsp), %ecx",
  "cbtw", "cwtl", "cltq", "cwtd", "cltd", "cqto",
  "movsb", "movsq", "rep movsb", "rep movsl", "stosw", "rep stosb", "rep stosq",
  "addr32 movsb", "addr32 rep movsq", "addr32 stosl", "addr32 rep stosw",
  -- arithmetic
  "leaq 8(%rax,%rbx,4), %rcx", "leal (%eax), %ecx", "lea sym(%rip), %rax",
  "leaq (,%rax,8), %rdx", "movq 16(,%rcx,4), %rax", "leal sym(,%ebx,2), %ecx",
  "addq $1, %rax", "addb %al, (%rsp)", "adcl (%rsp), %eax", "adcx %rax, %rbx",
  "adox (%rsp), %ecx", "incq %rax", "incb (%rsp)", "decw %ax", "negl %eax",
  "subq %rax, %rbx", "sbbb $1, %al", "cmpq $0, (%rsp)", "cmpl %eax, %ebx",
  "mulq %rbx", "mulb (%rsp)", "mulx %rax, %rbx, %rcx", "mulxl (%rsp), %eax, %ebx",
  "imulq %rbx", "imulw %ax, %bx", "imulq (%rsp), %rbx", "imulq $3, %rax, %rbx",
  "imull $-3, (%rsp), %eax",
  "divq %rbx", "div %ecx", "divw 8(%rsp)", "divb %ah", "idivq (%rsp)", "idiv %r8b", "idivl %eax",
  "idivw %dx",
  -- bitwise
  "testq $1, %rax", "testb %al, (%rsp)", "andq %rax, %rbx", "notq %rax",
  "orw $5, %ax", "xorl %eax, %eax",
  "shlq %rax", "shlq $3, %rax", "shlb %cl, (%rsp)", "salq $1, %rax",
  "shrw $2, %ax", "sarl %cl, %eax", "shldq $4, %rax, %rbx", "shrd %cl, %ax, (%rsp)",
  "rolq $1, %rax", "rorb %cl, %al", "rclq $1, %rax", "rcrl %cl, (%rsp)",
  "bswap %eax", "bswapq %rax",
  "tzcnt %rax, %rbx", "tzcntl (%rsp), %eax", "lzcnt %rcx, %rdx", "bsf %eax, %ecx", "bsr %eax, %ecx",
  "popcnt %rax, %rbx", "btcq $3, %rax", "btcl %eax, (%rsp)",
  "btw $3, %ax", "btl %eax, %ebx", "btq %rax, (%rsp)", "btsq $3, %rax", "btsl %eax, (%rsp)",
  "btrw %ax, %bx", "btrq $63, 8(%rsp)", "xchgq %rax, (%rsp)", "lock btsl %eax, (%rsp)", "lock btrq $1, (%rsp)",
  "lock addr32 incq 16", "lock incl 8(%eip)",
  "xaddq %rax, (%rsp)", "xadd %al, %bl", "xaddl %eax, 4(%rsp)", "xaddw %ax, %ax",
  "cmpxchgq %rbx, (%rsp)", "cmpxchg %ecx, %edx", "cmpxchgb %ah, (%rax)", "cmpxchgw %ax, 2(%rsp)",
  "cmpxchg16b (%rsp)", "cmpxchg16b 16(%rax,%rbx,8)", "cmpxchg16b (%eax)",
  "lock addq $1, (%rsp)", "lock xaddl %eax, (%rsp)", "lock cmpxchgb %cl, 1(%rax)", "lock cmpxchg16b (%rsp)",
  "lock xchgq %rax, (%rsp)", "lock incw (%rsp)", "lock notb (%eax)",
  "rorx $7, %rax, %rbx", "shlx %rcx, (%rsp), %rax", "shrx %ecx, %eax, %edx", "sarx %rcx, %rax, %rbx",
  -- flag control
  "cld", "std",
  -- control flow
  "foo:\n  jmp foo", "je foo", "jne .L1", "jb foo", "jae foo", "ja foo", "jbe foo",
  "jl foo", "jle foo", "jrcxz foo", "jecxz foo", "jcxz foo", "call foo", "call %rax",
  "jmp %rax",
  "jmp 8(%rax)", "call (%rsp)", "call *%rax", "jmp *8(%rax)", "jmp *sym(%rip)", "jmp *sym", "ret", "ud2", "hlt", "endbr64", "nop", "nop 5", ".align 16", ".align 16, 0x90",
  "jmp .+7", "call .-3", "jmp foo+8", "jmp .", "{disp32} jmp .+200", "nop 12",
  "data16 nop", "nopl (%rax)", "{disp8} nopl 0(%rax)", "{disp8} nopl 0(%rax,%rax,1)",
  "{disp8} nopw 0(%rax,%rax,1)", "{disp32} nopl 0(%rax)", "{disp32} nopl 0(%rax,%rax,1)",
  "{disp32} nopw 0(%rax,%rax,1)", "{disp8} movl 8(%rax), %eax",
  "notrack jmp *%rax", "notrack call *%rdx", "notrack jmp *(%rcx,%rax,8)", "notrack call *8(%rax)",
  "notrack jmp *sym(%rip)",
  "a:\nb: ret\n\nc:",
  "prefetcht0 (%rax)", "prefetcht1 64(%rsi,%rcx,4)", "prefetcht2 (%eax)",
  "prefetchnta sym(%rip)", "prefetcht0 16(,%rdx,8)", "prefetchnta 4096", "mfence",
  -- AVX
  "movups %xmm0, %xmm1", "vmovups (%rsp), %ymm2", "vmovups %zmm31, 64(%rsp)",
  "movaps %xmm3, %xmm4", "vmovaps %ymm0, %ymm1",
  "vmovdqa %ymm3, %ymm4", "vmovdqu (%rsp), %zmm6",
  "addps (%rax), %xmm5", "subps %xmm6, %xmm7",
  "andps %xmm0, %xmm1", "andpd (%rsp), %xmm2", "andnps 16(%rax), %xmm3", "andnpd %xmm4, %xmm5",
  "orps %xmm6, %xmm7", "orpd (%rax), %xmm8", "xorps %xmm0, %xmm0", "xorpd 32(%rsp), %xmm15",
  "pand %xmm1, %xmm2", "pandn (%rsp), %xmm3", "por %xmm4, %xmm5", "pxor 16(%rsp), %xmm6",
  "movdqu (%rsp), %xmm0", "movdqa %xmm1, 16(%rsp)", "paddd (%rax), %xmm2", "pshufb %xmm3, %xmm4",
  "pshufd $0x1b, %xmm5, %xmm6", "palignr $8, (%rsp), %xmm7", "pblendw $0xf0, %xmm8, %xmm9",
  "vmovdqu (%rsp), %xmm0", "vmovdqu %ymm1, 32(%rsp)", "vmovdqu %ymm2, %ymm3",
  "vmovd %eax, %xmm4", "vmovd 4(%rsp), %xmm5", "vmovd %xmm6, %r9d", "vmovd %xmm7, (%rsp)",
  "vmovq %rax, %xmm8", "vmovq 8(%rsp), %xmm9", "vmovq %xmm10, %rbx", "vmovq %xmm11, (%rsp)",
  "vmovq %xmm12, %xmm13", "vzeroupper",
  "movd %eax, %xmm4", "movd 4(%rsp), %xmm5", "movd %xmm6, %r9d", "movd %xmm7, (%rsp)",
  "movq %rax, %xmm8", "movq 8(%rsp), %xmm9", "movq %xmm10, %rbx", "movq %xmm11, (%rsp)",
  "movq %xmm12, %xmm13", "movss %xmm0, %xmm1", "movss 4(%rsp), %xmm2", "movss %xmm3, (%rsp)",
  "movsd %xmm4, %xmm5", "movsd 8(%rsp), %xmm6", "movsd %xmm7, 8(%rsp)",
  "movapd %xmm8, %xmm9", "movapd (%rsp), %xmm10", "movapd %xmm11, 16(%rsp)",
  "addss %xmm0, %xmm1", "addsd 8(%rsp), %xmm2", "subss (%rax), %xmm3", "subsd %xmm4, %xmm5",
  "mulss %xmm6, %xmm7", "mulsd (%rsp), %xmm8", "divss 4(%rsp), %xmm9", "divsd %xmm10, %xmm11",
  "sqrtss %xmm12, %xmm13", "sqrtsd (%rax), %xmm14", "minss %xmm15, %xmm0", "minsd 8(%rsp), %xmm1",
  "maxss (%rsp), %xmm2", "maxsd %xmm3, %xmm4", "cvtss2sd %xmm5, %xmm6", "cvtss2sd (%rsp), %xmm7",
  "cvtsd2ss %xmm8, %xmm9", "cvtsd2ss 8(%rax), %xmm10", "ucomiss %xmm11, %xmm12",
  "ucomisd (%rsp), %xmm13", "comiss 4(%rax), %xmm14", "comisd %xmm15, %xmm0",
  "cvtsi2ss %eax, %xmm1", "cvtsi2ss %r9, %xmm2", "cvtsi2ssl (%rsp), %xmm3", "cvtsi2ssq 8(%rsp), %xmm4",
  "cvtsi2sd %ecx, %xmm5", "cvtsi2sd %rdx, %xmm6", "cvtsi2sdl (%rax), %xmm7", "cvtsi2sdq (%rax), %xmm8",
  "cvttss2si %xmm9, %eax", "cvttss2si (%rsp), %r10", "cvttsd2si %xmm11, %r11d", "cvttsd2si 8(%rsp), %rbx",
  "vfmadd132ss %xmm0, %xmm1, %xmm2", "vfmadd132sd 8(%rsp), %xmm3, %xmm4", "vfmadd213ss (%rax), %xmm5, %xmm6",
  "vfmadd213sd %xmm7, %xmm8, %xmm9", "vfmadd231ss %xmm10, %xmm11, %xmm12", "vfmadd231sd (%rsp), %xmm13, %xmm14",
  "vfmsub132ss 4(%rax), %xmm15, %xmm0", "vfmsub132sd %xmm1, %xmm2, %xmm3", "vfmsub213ss %xmm4, %xmm5, %xmm6",
  "vfmsub213sd 8(%rax), %xmm7, %xmm8", "vfmsub231ss (%rsp), %xmm9, %xmm10", "vfmsub231sd %xmm11, %xmm12, %xmm13",
  "vfnmadd132ss %xmm14, %xmm15, %xmm0", "vfnmadd132sd (%rax), %xmm1, %xmm2", "vfnmadd213ss 4(%rsp), %xmm3, %xmm4",
  "vfnmadd213sd %xmm5, %xmm6, %xmm7", "vfnmadd231ss %xmm8, %xmm9, %xmm10", "vfnmadd231sd 8(%rsp), %xmm11, %xmm12",
  "vfnmsub132ss (%rax), %xmm13, %xmm14", "vfnmsub132sd %xmm15, %xmm0, %xmm1", "vfnmsub213ss %xmm2, %xmm3, %xmm4",
  "vfnmsub213sd (%rsp), %xmm5, %xmm6", "vfnmsub231ss %xmm7, %xmm8, %xmm9", "vfnmsub231sd 16(%rax), %xmm10, %xmm11",
  "vfmadd231sd %xmm16, %xmm17, %xmm31",
  "sha256rnds2 %xmm0, %xmm2, %xmm1", "sha256rnds2 (%rax), %xmm3", "sha256rnds2 %xmm0, %xmm4", "sha256msg1 %xmm4, %xmm5",
  "sha256msg2 16(%rsp), %xmm6",
  "vmovdqu32 (%rsp), %zmm0", "vmovdqa32 %zmm1, 64(%rsp)", "vpaddd %zmm2, %zmm3, %zmm4",
  "vpaddd (%rax), %ymm5, %ymm6", "vprord $7, %zmm7, %zmm8", "vpsrld $3, %xmm9, %xmm10",
  "vpternlogd $0xca, %zmm11, %zmm12, %zmm13", "vpternlogd $0x96, 64(%rsp), %zmm14, %zmm31",
  "vpshufb %zmm0, %zmm1, %zmm2", "vpshufb (%rax), %ymm3, %ymm4", "vshufps $0x44, %zmm5, %zmm6, %zmm7",
  "vshufps $0xdd, 64(%rsp), %xmm8, %xmm9", "vpermi2q %zmm10, %zmm11, %zmm12", "vpermi2d (%rsp), %zmm13, %zmm24",
  "vinserti64x4 $1, %ymm14, %zmm15, %zmm16", "vinserti64x4 $0, 32(%rsp), %zmm17, %zmm18",
  -- data words: a label, a difference of labels, a literal
  ".short sym", "a:\nb:\n  .short b - a", ".short 7",
  ".long sym", "a:\nb:\n  .long b-a", ".long -1",
  ".quad sym", "a:\nb:\n  .quad b-a", ".quad 0xFFFFFFFFFFFFFFFF", ".quad sym+8",
  "movq $b-a, %rax",
  -- segment overrides
  "movq %fs:0, %rax", "movq %fs:0x28, %rax", "movl %fs:sym, %eax", "addq %fs:0, %rax",
  "movq %rax, %gs:8(%rbx,%rcx,4)", "movb $1, %fs:(%eax)", "leaq %fs:8(%rax), %rcx",
  "pushq %fs:(,%rax,8)", "call %gs:8", "call *%fs:8(%rax)", "jmp *%fs:0",
  "movups %fs:16(%rax), %xmm0", "cmpxchg16b %fs:16", "lock cmpxchg16b %gs:(%rax)", "prefetcht0 %gs:(%rax)",
  -- symbols with relocation modifiers
  "movq foo@GOTPCREL(%rip), %rax", "movq foo@GOTPCREL+4(%rip), %rax", "leaq foo@GOTPCREL(%rip), %rax",
  "call foo@PLT", "jmp foo@PLT", "call foo@PLT+4", "movq $x@tpoff, %rax", "movq $x@tpoff-8, %rax",
  "leaq x@tpoff+8(%rax), %rcx", "movq x@gottpoff(%rip), %rax", "leaq x@tlsgd(%rip), %rdi",
  "leaq x@tlsld(%rip), %rdi", "leaq x@dtpoff(%rax), %rcx", ".long x@dtpoff", ".quad x@tpoff",
  -- a jump table: clang -O2 output for a three-case switch
  jumpTable
]

/-- info: [] -/
#guard_msgs in
#eval corpus.filterM (fun s => (!·) <$> roundtrips s)

-- Data words keep their symbolic value.
run_meta do
  let p ← Meta.parse ".LJT:\n  .long .Lcase0 - .LJT\n  .quad 5"
  assert! p == [.label ".LJT", .word 4 (.sub (.label ".Lcase0") (.label ".LJT")),
      .word 8 (.int64 5)]


-- The jump-table entries are label differences, kept symbolic, so a jump table round-trips
-- without fixing the layout.
run_meta do
  let p ← Meta.parse jumpTable
  let table := p.drop (p.length - 3)
  assert! table == [0, 1, 2].map (fun k => .word 4 (.sub (.label s!".Lcase{k}") (.label ".LJTI0_0"))) &&
    (table.map (Directive.fakeSize 0 ·)).sum == 12

-- Data words print with the directive of their size.
#guard toATT [.word 1 (.label "a"), .word 2 (.label "a"), .word 4 (.int64 3),
    .word 8 (.sub (.label "b") (.label "a"))] == ".byte a\n.short a\n.long 3\n.quad b-a"

run_meta do
  assert! ← ["cmove %ax, %bx", "cmovzl %eax, %ebx", "cmovnew %ax, %bx", "cmovnel %eax, %ebx", "cmovneq %rax, %rbx"].allM roundtrips

-- The 8-bit accumulator sign extensions, which the parser never produces, print as spellings that GNU as
-- rejects rather than as another instruction.
#guard toATT [.instr (.regular .W64 .W8 .cbw false), .instr (.regular .W64 .W8 .cwd false)] == "cbwb\ncwdb"
-- `nop N` prints as the SDM's recommended NOP of length `N`, where there is one, and branches to
-- constants `.rel k` (`k` bytes after the instruction) relative to its start `.`, pinning the
-- length: a `jmp` is 2 bytes if `k` fits 8 bits and 5 bytes with `{disp32}` otherwise, a `call` 5.
#guard toATT ([2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun n => .instr (.regular .W64 .W64 (.nop n) false))) ==
  "data16 nop\nnopl (%rax)\n{disp8} nopl 0(%rax)\n{disp8} nopl 0(%rax,%rax,1)\n" ++
  "{disp8} nopw 0(%rax,%rax,1)\n{disp32} nopl 0(%rax)\n{disp32} nopl 0(%rax,%rax,1)\n" ++
  "{disp32} nopw 0(%rax,%rax,1)\nnop 10"
#guard toATT ([(.jmp (.rel (.int64 127)) false), .jmp (.rel (.int64 (-128))) false, .jmp (.rel (.int64 128)) false,
    .jmp (.rel (.int64 (-129))) false, .call (.rel (.int64 (-5))) false, .call (.rel (.int64 3)) false].map
    (.instr <| .regular .W64 .W64 · false)) ==
  "jmp .+129\njmp .-126\n{disp32} jmp .+133\n{disp32} jmp .-124\ncall .+0\ncall .+8"

-- Other `.rel e` targets lie `e` bytes after the instruction too: for a label `e` that is no address GNU
-- as can express, and it rejects the printed sum of two addresses.
#guard toATT [.instr (.regular .W64 .W64 (.jmp (.rel (.label "l")) false) false),
    .instr (.regular .W64 .W64 (.call (.rel (.label "l")) false) false)] ==
  "{disp32} jmp .+5+l\ncall .+5+l"

-- Printed `.rel k` branches read back as targets relative to `.`.
run_meta do
  let p ← Meta.parse (toATT [.instr (.regular .W64 .W64 (.jmp (.rel (.int64 (-129))) false) false)])
  unless p == [.instr (.regular .W64 .W64 (.jmp (.rel
      (.sub (.sub .before_current_instruction (.int64 124)) .after_current_instruction)) false) false)] do
    throwError "{repr p}"

-- 32-bit absolute addresses print with `addr32`, 32-bit rip-relative ones with `%eip`.
#guard toATT ([⟨none, none, .int64 16, none⟩,
    ⟨some .rip, none, .sub (.label "sym") .after_current_instruction, none⟩].map
    fun a => .instr (.regular .W32 .W64 (.mov (.reg .rax) (.mem a)) false)) ==
  "addr32 movq 16, %rax\nmovq sym(%eip), %rax"

-- Printed form is canonical AT&T.
run_meta do
  let p ← Meta.parse "movq %rax, -16(%rbp,%rcx,8)\nfoo: imul $3, 8(%eax), %ebx\njne foo\nnop"
  assert! toATT p == "movq %rax, -16(%rbp,%rcx,8)\nfoo:\nimull $3, 8(%eax), %ebx\njne foo\nnop"

-- Symbol modifiers print in GNU as's spelling, whatever their case in the source.
run_meta do
  let p ← Meta.parse "movq foo@gotpcrel(%rip), %rax\ncall foo@plt\nmovq $x@TPOFF, %rax\nleaq x@TLSGD(%rip), %rdi"
  unless toATT p == "movq foo@GOTPCREL(%rip), %rax\ncall foo@PLT\nmovq $x@tpoff, %rax\nlea x@tlsgd(%rip), %rdi" do
    throwError "symbol modifiers are not printed canonically: {toATT p}"
-- `stripDirectives` keeps a label written with a space before its colon (even `.tlsdesccall :`), and
-- a data directive with a colon in its comment.
run_meta do
  let p ← Meta.parse (stripDirectives ".Ltarget :\nnop\n.quad 42 # note: value\njmp .Ltarget")
  assert! toATT p == ".Ltarget:\nnop\n.quad 42\njmp .Ltarget"
run_meta do
  let p ← Meta.parse (stripDirectives "jmp .tlsdesccall\n.tlsdesccall :\nnop")
  assert! toATT p == "jmp .tlsdesccall\n.tlsdesccall:\nnop"

-- Every program in the hardware test corpus round-trips.
run_meta do
  for f in ← System.FilePath.readDir "Kraken/X64/Test/asm" do
    if f.path.extension == some "S" then
      unless ← roundtrips (stripDirectives (← IO.FS.readFile f.path)) do
        throwError s!"{f.path} does not round-trip"

-- Indirect branches print with `*`; without it, GNU `as` warns.
run_meta do
  let p ← Meta.parse "call %rax\njmp 8(%rax)\njmp *foo\njmp foo\ncall %gs:8"
  unless toATT p == "call *%rax\njmp *8(%rax)\njmp *foo\njmp foo\ncall *%gs:8" do
    throwError "indirect branches print without `*`: {toATT p}"
