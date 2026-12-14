module

/-
  Parser Tests - Extracted from Parser.lean
  Uses #guard_msgs to verify parser output against expected results.
-/

public import Lean
public meta import Lean
public import Kraken.X64.Parser
public meta import Kraken.X64.Parser
import Kraken.X64.PrintATT
meta import Kraken.X64.PrintATT

section Tests
open Lean Meta Kraken.X64.Parser

open Instr Operand Reg Kraken

-- Test: Simple instruction
/--
info: ⸨prog|
  addq %rax, %rbx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| addq %rax, %rbx ⸩

-- Test: Immediate operand
/--
info: ⸨prog|
  movq $42, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $42, %rax ⸩
-- Expected: [.Instr { address_size := .W64, operation_size := .W64, operation := .mov (.Reg (.low .rax .W64)) (.imm 42) }]

/--
info: ⸨prog|
  movq $0, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $0, %rax ⸩

/--
info: ⸨prog|
  pushq $0⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| pushq $0x0 ⸩

/--
info: ⸨prog|
  pushq $0⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| pushq $0 ⸩

-- Test: unsuffixed push and pop take their width from a register, else 64 bits
/--
info: ⸨prog|
  pushw %ax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| push %ax ⸩

/--
info: ⸨prog|
  pushq $1⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| push $1 ⸩

/--
info: ⸨prog|
  pushq (%rax)⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| push (%rax) ⸩

/--
info: ⸨prog|
  popw %ax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| pop %ax ⸩

/--
info: ⸨prog|
  popq (%rax)⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| pop (%rax) ⸩

-- Test: `leave` and `leaveq` release a stack frame at 64 bits
/--
info: ⸨prog|
  leave
  leave⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leave; leaveq ⸩

#guard ⸨instr| leave ⸩ = Instr.regular .W64 .W64 .leave false

-- Test: `leavew` pops a 16-bit frame pointer
/--
info: ⸨prog|
  leavew⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leavew ⸩

#guard ⸨instr| leavew ⸩ = Instr.regular .W64 .W16 .leave false

-- Test: Memory operand with displacement
/--
info: ⸨prog|
  movq 8(%rsp), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq 8(%rsp), %rax ⸩
-- Expected: [.Instr { address_size := .W64, operation_size := .W64, operation := .mov (.Reg (.low .rax .W64)) (.mem .rsp .none 1 8) }]

-- Test: Memory operand with index and scale
/--
info: ⸨prog|
  movq (%rsi, %r15, 8), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq (%rsi, %r15, 8), %rax ⸩
-- Expected: [.Instr { address_size := .W64, operation_size := .W64, operation := .mov (.Reg (.low .rax .W64)) (.mem .rsi (some .r15) 8 0) }]

-- Test: a leading 0 marks an octal number, as in GNU as
/--
info: ⸨prog|
  movq $27, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $033, %rax ⸩

/--
info: ⸨prog|
  movq -8(%rsi, %r15, 8), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq -010(%rsi, %r15, 010), %rax ⸩

-- Test: movsx/movzx with a memory source, movslq and movsxd
/--
info: ⸨prog|
  movsbw (%rax), %bx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movsbw (%rax), %bx ⸩

/--
info: ⸨prog|
  movsbl (%rax), %ebx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movsbl (%rax), %ebx ⸩

/--
info: ⸨prog|
  movslq (%rax), %rbx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movslq (%rax), %rbx ⸩

/--
info: ⸨prog|
  movsx %eax, %rbx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movslq %eax, %rbx ⸩

/--
info: ⸨prog|
  movslq (%rax), %rbx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movsxd (%rax), %rbx ⸩

/--
info: ⸨prog|
  movsx %eax, %rbx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movsxd %eax, %rbx ⸩

/--
info: ⸨prog|
  movzbl (%rax), %ebx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movzbl (%rax), %ebx ⸩

-- Test: Labeled instruction
/--
info: ⸨prog|
  loop:
  addq $1, %rcx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| loop: addq $1, %rcx ⸩
-- Expected: [.Label "loop", .Instr { address_size := .W64, operation_size := .W64, operation := .add (.Reg (.low .rcx .W64)) (.imm 1) }]

-- Test: Conditional jump
/--
info: ⸨prog|
  jnz loop⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| jnz loop ⸩
-- Expected: [.Instr { address_size := .W64, operation_size := .W64, operation := .jcc .nz "loop" }]

-- Symbol operands, as in GNU as: a bare symbol is a memory operand at that
-- absolute address (a load, not the address), `$sym` is the symbol's address
-- as an immediate, and `sym(%rip)` / `sym(%reg)` are memory operands with a
-- symbolic displacement.
/--
info: ⸨prog|
  movq sym, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq sym, %rax ⸩

/--
info: ⸨prog|
  movq $sym, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $sym, %rax ⸩

/--
info: ⸨prog|
  movq $sym+8, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $sym+8, %rax ⸩

/--
info: ⸨prog|
  movq sym(%rip), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq sym(%rip), %rax ⸩

/--
info: ⸨prog|
  movq sym+8(%rip), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq sym+8(%rip), %rax ⸩

/--
info: ⸨prog|
  movq sym(%rax), %rbx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq sym(%rax), %rbx ⸩

/--
info: ⸨prog|
  movq sym-8(%rax, %rcx, 4), %rbx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq sym-8(%rax,%rcx,4), %rbx ⸩

/--
info: ⸨prog|
  addq %rax, sym⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| addq %rax, sym ⸩

/--
info: ⸨prog|
  movups sym(%rip), %xmm0⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movups sym(%rip), %xmm0 ⸩

-- Neighbouring forms: lea, branch targets, numeric
-- RIP-relative offsets.
/--
info: ⸨prog|
  lea sym(%rip), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leaq sym(%rip), %rax ⸩

/--
info: ⸨prog|
  lea sym(%rax), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leaq sym(%rax), %rax ⸩

/--
info: ⸨prog|
  jmp sym⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| jmp sym ⸩

/--
info: ⸨prog|
  call sym⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| call sym ⸩

/--
info: ⸨prog|
  call *%rax
  jmp *8(%rax)⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| call *%rax
              jmp *8(%rax) ⸩

-- The `*` of an indirect branch is optional, as in GNU `as`.
#guard ⸨prog| call *%rax ⸩ = ⸨prog| call %rax ⸩
#guard ⸨prog| jmpq *(%rsp) ⸩ = ⸨prog| jmp (%rsp) ⸩

-- `jmp *sym` jumps to the address stored at `sym`, unlike `jmp sym`.
/--
info: ⸨prog|
  jmp *sym
  jmp sym⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| jmp *sym
              jmp sym ⸩

/--
info: ⸨prog|
  notrack jmp *%rax
  notrack call *8(%rax)⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| notrack jmp *%rax; notrack call *8(%rax) ⸩

-- As without `notrack`, the `*` is optional.
#guard ⸨prog| notrack jmp %rax ⸩ = ⸨prog| notrack jmp *%rax ⸩
#guard ⸨prog| notrack jmp *(%rcx,%rax,8) ⸩ ==
  [.instr (.regular .W64 .W64 (.jmp (.mem ⟨some (.reg .rcx), some ⟨.rax, .W64⟩, .int64 0, none⟩) true) false)]

/-- error: notrack applies to jmp and call -/
#guard_msgs in
#check ⸨prog| notrack ret ⸩

/-- error: notrack applies to indirect jmp and call -/
#guard_msgs in
#check ⸨prog| notrack jmp foo ⸩

/-- error: notrack cannot be combined with a segment override -/
#guard_msgs in
#check ⸨prog| notrack jmp *%fs:8(%rax) ⸩

/-- error: notrack applies to indirect jmp and call -/
#guard_msgs in
#check ⸨prog| notrack call foo ⸩

/--
info: ⸨prog|
  movq 8(%rip), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq 8(%rip), %rax ⸩

-- Like a bare symbol, a bare number is a memory operand at that absolute
-- address (`as`: `mov 0x1,%rax`, `xor %rax,0x1`).
/--
info: ⸨prog|
  movq 1, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq 1, %rax ⸩

/--
info: ⸨prog|
  xorq %rax, 1⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| xorq %rax, 1 ⸩

-- Symbols with relocation modifiers (`sym@GOTPCREL`, `sym@PLT`, TLS). The modifiers that the assembler makes
-- PC-relative are relative to the end of the instruction, like labels in `(%rip)` displacements and branch
-- targets.
#guard ⸨instr| movq foo@GOTPCREL(%rip), %rax ⸩ = Instr.regular .W64 .W64 (.mov (.reg (.low .rax .W64))
  (.mem { base := some .rip, idx := none, disp := .sub (.sym .got "foo") .after_current_instruction })) false
#guard ⸨instr| movq foo@GOTPCREL+4(%rip), %rax ⸩ = Instr.regular .W64 .W64 (.mov (.reg (.low .rax .W64))
  (.mem { base := some .rip, idx := none,
          disp := .sub (.add (.sym .got "foo") (.int64 4)) .after_current_instruction })) false
#guard ⸨instr| call foo@PLT ⸩ =
  Instr.regular .W64 .W64 (.call (.rel (.sub (.sym .plt "foo") .after_current_instruction)) false) false
#guard ⸨instr| movq $x@tpoff, %rax ⸩ = Instr.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.imm (.sym .tpoff "x"))) false
#guard ⸨instr| leaq x@dtpoff-8(%rax), %rcx ⸩ = Instr.regular .W64 .W64
  (.lea (.low .rcx .W64) { base := some (.reg .rax), idx := none, disp := .sub (.sym .dtpoff "x") (.int64 8) }) false
#guard ⸨dir| .quad x@tpoff ⸩ = .word 8 (.sym .tpoff "x")

-- Modifiers are case-insensitive, as in GNU as.
#guard ⸨instr| movq foo@gotpcrel(%rip), %rax ⸩ = ⸨instr| movq foo@GOTPCREL(%rip), %rax ⸩
#guard ⸨instr| call foo@plt ⸩ = ⸨instr| call foo@PLT ⸩
#guard ⸨instr| movq $x@TPOFF, %rax ⸩ = ⸨instr| movq $x@tpoff, %rax ⸩

/--
info: ⸨prog|
  movq foo@GOTPCREL(%rip), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq foo@GOTPCREL(%rip), %rax ⸩

/--
info: ⸨prog|
  movq foo@GOTPCREL+4(%rip), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq foo@GOTPCREL+4(%rip), %rax ⸩

/--
info: ⸨prog|
  call foo@PLT⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| call foo@PLT ⸩

/--
info: ⸨prog|
  jmp foo@PLT⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| jmp foo@PLT ⸩

/--
info: ⸨prog|
  movq $x@tpoff-8, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $x@tpoff-8, %rax ⸩

/--
info: ⸨prog|
  lea x@tpoff+8(%rax), %rcx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leaq x@tpoff+8(%rax), %rcx ⸩

/--
info: ⸨prog|
  movq x@gottpoff(%rip), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq x@gottpoff(%rip), %rax ⸩

/--
info: ⸨prog|
  lea x@tlsgd(%rip), %rdi⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leaq x@tlsgd(%rip), %rdi ⸩

/--
info: ⸨prog|
  lea x@tlsld(%rip), %rdi⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leaq x@tlsld(%rip), %rdi ⸩

/--
info: ⸨prog|
  lea x@dtpoff(%rax), %rcx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leaq x@dtpoff(%rax), %rcx ⸩

/--
info: ⸨prog|
  .long x@dtpoff⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| .long x@dtpoff ⸩

/-- info: ⸨const| foo@GOTPCREL ⸩ : ConstExpr -/
#guard_msgs in
#check ConstExpr.sym .got "foo"

-- Outside a PC-relative position, a PC-relative modifier is not delaborated in place (it would not elaborate).
/-- info: ⸨operand| $❰⸨const| foo@GOTPCREL ⸩❱ ⸩ : Operand Width.W64 -/
#guard_msgs in
#check (Operand.imm (.sym .got "foo") : Operand .W64)

-- Test: Multi-line program
/--
info: ⸨prog|
  movq $0, %rax
  loop:
  addq $1, %rax
  cmpq $10, %rax
  jnz loop⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  movq $0, %rax
loop:
  addq $1, %rax
  cmpq $10, %rax
  jne loop
⸩

-- Test: Negative immediate
/--
info: ⸨prog|
  addq $-1, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| addq $-1, %rax ⸩

-- Test: Hex immediate
/--
info: ⸨prog|
  movq $255, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $0xff, %rax ⸩

-- Test: mulx instruction
/--
info: ⸨prog|
  mulx %r8, %r9, %r10⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| mulxq %r8, %r9, %r10 ⸩

-- Test: xor for zeroing
/--
info: ⸨prog|
  xorq %rax, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| xorq %rax, %rax ⸩

-- Test: lea with complex addressing
/--
info: ⸨prog|
  lea 16(%rbp, %rcx, 4), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leaq 16(%rbp, %rcx, 4), %rax ⸩

-- Test: an index register with no base register
/--
info: ⸨prog|
  lea (, %rax, 8), %rdx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leaq (, %rax, 8), %rdx ⸩

/--
info: ⸨prog|
  movq 16(, %rcx, 4), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq 16(,%rcx,4), %rax ⸩

-- Test: with no base, an index that is not a literal `none` must not be dropped
/--
info: regular Width.W64 Width.W64 (Operation.lea (⸨reg| %rdx ⸩) { base := none, idx := i, disp := ⸨const| 5 ⸩ }) false : Instr
-/
#guard_msgs in
variable (i : Option AddrIndex) in
#check (Instr.regular .W64 .W64 (.lea (.low .rdx .W64) ⟨none, i, .int64 5, none⟩) false : Instr)

/--
info: ⸨prog|
  lea 16(%ebp, %ecx, 4), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leaq 16(%ebp, %ecx, 4), %rax ⸩

section segment_overrides

#guard ⸨instr| movq %fs:0, %rax ⸩ = Instr.regular .W64 .W64
  (.mov (.reg (.low .rax .W64)) (.mem { base := none, idx := none, disp := .int64 0, seg := some .fs })) false
#guard ⸨instr| movl %fs:sym, %eax ⸩ = Instr.regular .W64 .W32
  (.mov (.reg (.low .rax .W32)) (.mem { base := none, idx := none, disp := .label "sym", seg := some .fs })) false
#guard ⸨instr| addq %gs:8(%rax, %rbx, 4), %rcx ⸩ = Instr.regular .W64 .W64
  (.add (.reg (.low .rcx .W64))
    (.mem { base := some (.reg .rax), idx := some ⟨.rbx, .W32⟩, disp := .int64 8, seg := some .gs })) false
#guard ⸨instr| movb $1, %fs:(, %ecx, 8) ⸩ = Instr.regular .W32 .W8
  (.mov (.mem { base := none, idx := some ⟨.rcx, .W64⟩, disp := .int64 0, seg := some .fs }) (.imm (.int64 1))) false
#guard ⸨instr| leaq %fs:8(%rax), %rcx ⸩ = Instr.regular .W64 .W64
  (.lea (.low .rcx .W64) { base := some (.reg .rax), idx := none, disp := .int64 8, seg := some .fs }) false

/--
info: ⸨prog|
  movq %fs:40, %rax
  movl %fs:sym, %eax
  movq %rax, %gs:-8(%rbp, %rcx, 8)
  movb $1, %fs:(%eax)⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  movq %fs:0x28, %rax
  movl %fs:sym, %eax
  movq %rax, %gs:-8(%rbp, %rcx, 8)
  movb $1, %fs:(%eax)
⸩

end segment_overrides

section data_words

/--
info: ⸨prog|
  .long end-start⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| .long end - start ⸩

/--
info: ⸨prog|
  .quad sym⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| .quad sym ⸩

/--
info: ⸨prog|
  .short 7⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| .short 7 ⸩

/--
info: ⸨prog|
  .long sym+8⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| .long sym+8 ⸩

/--
info: ⸨prog|
  .quad -1⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| .quad -1 ⸩

/--
info: ⸨prog|
  movq $b-a, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $b-a, %rax ⸩

-- A label that begins with a directive word is still a label.
/--
info: ⸨prog|
  .longest:
  nop⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
.longest:
  nop
⸩

-- The jump table of clang's `sel` (as in `PrintATTTests.jumpTable`) elaborates to the same words as
-- the combinator parser produces.
#guard (⸨prog|
sel:
  cmpl $2, %edi
  ja .Ldefault
  movl %edi, %eax
  leaq .LJTI0_0(%rip), %rcx
  movslq (%rcx,%rax,4), %rax
  addq %rcx, %rax
  jmp %rax
.Lcase0:
  movl $10, %eax
  ret
.Lcase1:
  movl $20, %eax
  ret
.Lcase2:
  movl $30, %eax
  ret
.Ldefault:
  xorl %eax, %eax
  ret
  .align 4
.LJTI0_0:
  .long .Lcase0 - .LJTI0_0
  .long .Lcase1 - .LJTI0_0
  .long .Lcase2 - .LJTI0_0
⸩ : Program).drop 22 ==
  [0, 1, 2].map (fun k => .word 4 (.sub (.label s!".Lcase{k}") (.label ".LJTI0_0")))

/-- Printing `p` in AT&T syntax and reading it back with the combinator parser gives `p`. -/
def agreesWithCombinatorParser (p : Program) : MetaM Bool := do
  return (← Kraken.X64.Parser.Meta.parse (Kraken.X64.toATT p)) == p

run_meta do
  assert! ← [⸨prog| .long end - start ⸩, ⸨prog| .quad sym ⸩, ⸨prog| .short 7 ⸩, ⸨prog| .long sym+8 ⸩,
    ⸨prog| .quad -1 ⸩, ⸨prog| movq $b-a, %rax ⸩, ⸨prog|
.longest:
  nop
⸩].allM agreesWithCombinatorParser

end data_words

section error_reporting

local elab "elabX64% " s:str : term => elabX64 s.getString

/-- error: <input>:1:5: unexpected end of input -/
#guard_msgs in
#check elabX64% ".long"

/-- error: <input>:1:12: expected 'fs', 'gs' or x64_reg_name -/
#guard_msgs in
#check elabX64% "xorq %rax, %unlikely"

/-- error: type error: w64 != w32 -/
#guard_msgs in
#check ⸨prog| mov (%rax, %ebx), %rax ⸩

/-- error: can't have two memory operands -/
#guard_msgs in
#check ⸨prog| mov (%rax), (%rax) ⸩

/-- error: high byte register cannot be used for an addrexpr -/
#guard_msgs in
#check ⸨prog| mov $2, (%ah) ⸩

/-- error: <input>:1:9: unexpected end of input; expected ',' -/
#guard_msgs in
#check elabX64% "addq %rax"

/-- error: expected register or memory operand, got $ -/
#guard_msgs in
#check ⸨prog| xorq %rax, $1 ⸩

/-- error: can't have two memory operands -/
#guard_msgs in
#check ⸨prog| movq sym, sym2 ⸩

/-- error: absolute branch targets are not supported -/
#guard_msgs in
#check ⸨prog| jmp 0x10 ⸩

-- Outside a `(%rip)` displacement or a branch target, the assembler would make a PC-relative modifier relative
-- to the place it is stored.
/-- error: `@GOTPCREL` is PC-relative, so it is only supported in a `(%rip)` displacement or a branch target -/
#guard_msgs in
#check ⸨prog| movq foo@GOTPCREL(%rax), %rax ⸩

/-- error: `@PLT` is PC-relative, so it is only supported in a `(%rip)` displacement or a branch target -/
#guard_msgs in
#check ⸨prog| movq $foo@PLT, %rax ⸩

/-- error: `@tlsgd` is PC-relative, so it is only supported in a `(%rip)` displacement or a branch target -/
#guard_msgs in
#check ⸨prog| .quad x@tlsgd ⸩

/-- error: unsupported symbol modifier `@GOT` -/
#guard_msgs in
#check ⸨prog| movq foo@GOT, %rax ⸩

/-- error: <input>:1:4: unexpected end of input -/
#guard_msgs in
#check elabX64% "addq"

/-- error: <input>:3:2: expected ',' -/
#guard_msgs in
#check elabX64% "
  addq %rax
  cmpq $10, %rax
"

/-- error: type error: w64 != w32 -/
#guard_msgs in
#check ⸨prog| movq %eax, %rbx ⸩

/-- error: invalid scale 3, must be 1, 2, 4, or 8 -/
#guard_msgs in
#check ⸨prog| movq (%rax, %rcx, 3), %rbx ⸩

/-- error: <input>:1:16: unexpected element; expected ';' -/
#guard_msgs in
#check elabX64% "movq %rax, %rbx garbage"

/-- error: <input>:1:9: unexpected element; expected ';' -/
#guard_msgs in
#check elabX64% "shlq %rcx, %rax"

/-- error: <input>:1:0: expected end of input -/
#guard_msgs in
#check elabX64% "foo\n:"

/-- error: lock applies to general-purpose instructions -/
#guard_msgs in
#check ⸨prog| lock vmovups %ymm0, (%rsp) ⸩

/-- error: invalid instruction syntax -/
#guard_msgs in
#check ⸨prog| lock lock incq (%rsp) ⸩

end error_reporting

section syntax_cat_and_include

/--
info: ⸨prog|
  loop:
  addq $1, %rax
  jnz loop⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  loop:
    addq $1, %rax
    jnz loop
⸩

/--
info: ⸨prog|
  nop⸩ : List _root_.Directive
-/
#guard_msgs in
#check include_x64 "Kraken/X64/Test/asm/test_nop.S"

/--
info: ⸨prog|
  aa.1.aa.1:
  jmp .L.str.1.llvm.12345⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  aa.1.aa.1:
    jmp .L.str.1.llvm.12345
⸩

/-- info: ⸨dir| addq $1, %rax ⸩ : Kraken.Directive Instr ConstExpr -/
#guard_msgs in
#check ⸨dir| addq $1, %rax ⸩

/-- info: ⸨dir 1| addq $1, %rax ⸩ : Sized _root_.Directive -/
#guard_msgs (whitespace := lax) in
variable {p : Program} [l : Kraken.Layout p] in
#check ({directive := ⸨dir| addq $1, %rax ⸩, size := l.size 1} : Sized _root_.Directive)

/--
info: ⸨prog|
  tzcnt %rax, %rbx
  lzcnt %rax, %rcx
  bsf %eax, %ecx
  bsr %eax, %ecx
  popcnt %rax, %rbx
  btcq $3, %rax
  btq $3, %rax
  btsl %eax, (%rsp)
  btrw %ax, %bx
  xchgq %rax, (%rsp)
  xchgq %rax, (%rsp)
  xadd %rax, (%rsp)
  xadd %al, %bl
  cmpxchg %ecx, (%rsp)
  cmpxchg %rcx, %rdx
  cmpxchg16b (%rsp)
  rorx $7, %rax, %rbx
  shlx %rcx, (%rsp), %rax
  shrx %ecx, %eax, %edx
  sarx %rcx, %rax, %rbx
  vmovaps %ymm0, %ymm1
  vmovdqa %ymm3, %ymm4
  vmovdqu (%rsp), %zmm6
  vzeroupper⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  tzcnt %rax, %rbx
  lzcnt %rax, %rcx
  bsf %eax, %ecx
  bsr %eax, %ecx
  popcnt %rax, %rbx
  btcq $3, %rax
  btq $3, %rax
  btsl %eax, (%rsp)
  btrw %ax, %bx
  xchgq %rax, (%rsp)
  xchgq (%rsp), %rax
  xaddq %rax, (%rsp)
  xaddb %al, %bl
  cmpxchgl %ecx, (%rsp)
  cmpxchg %rcx, %rdx
  cmpxchg16b (%rsp)
  rorx $7, %rax, %rbx
  shlx %rcx, (%rsp), %rax
  shrx %ecx, %eax, %edx
  sarx %rcx, %rax, %rbx
  vmovaps %ymm0, %ymm1
  vmovdqa %ymm3, %ymm4
  vmovdqu (%rsp), %zmm6
  vzeroupper
⸩

end syntax_cat_and_include

section antiquotations

variable {w : Width} (r : Reg w) (q : Reg .W64) (r64 : Reg64) (v : AvxReg .W256)

-- Test: an antiquoted register decides the width of its instruction, which may be a variable
/--
info: ⸨prog|
  add $2, %❰r❱⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| add $2, %❰r❱ ⸩

-- Test: antiquoted and concrete registers unify
/--
info: ⸨prog|
  movq %rax, %❰q❱⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| mov %rax, %❰q❱ ⸩

-- Test: a width suffix must agree with the antiquoted register's width
/--
error: Type mismatch
  r
has type
  Reg w
but is expected to have type
  Reg Width.W64
-/
#guard_msgs in
#check ⸨prog| addq $1, %❰r❱ ⸩

/-- error: type error: w != w32 -/
#guard_msgs in
#check ⸨prog| add %❰r❱, %eax ⸩

-- Test: in address positions, antiquotations denote `Reg64`
/--
info: ⸨prog|
  movq 8(%❰r64❱, %rax, 4), %rcx⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| mov 8(%❰r64❱, %rax, 4), %rcx ⸩

-- Test: AVX registers
/--
info: ⸨prog|
  vmovups (%rax), %❰v❱⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| vmovups (%rax), %❰v❱ ⸩

-- Test: a width that no operand or suffix determines is an error
/-- error: could not infer operand width -/
#guard_msgs in
#check ⸨prog| add $1, (%rax) ⸩

-- Test: the source of a widening move must be narrower than its destination
/-- error: source width w64 must be narrower than destination width w16 -/
#guard_msgs in
#check ⸨prog| movsx %rax, %bx ⸩

-- Test: antiquotations for operands, instructions and directives
variable (o : Operand .W32) (rm : RegOrMem w) (av : AvxRegOrMem .W128) (rt : RelRegOrMem) (i : Instr) (d : Directive)

/--
info: ⸨prog|
  addl ❰o❱, %eax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| add ❰o❱, %eax ⸩

/--
info: ⸨prog|
  inc ❰rm❱⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| inc ❰rm❱ ⸩

/--
info: ⸨prog|
  movaps ❰av❱, %xmm1⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| movaps ❰av❱, %xmm1 ⸩

/--
info: ⸨prog|
  jmp ❰rt❱⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| jmp ❰rt❱ ⸩

/--
info: ⸨prog|
  ❰Directive.instr i❱
  ❰d❱
  ret⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| ❰.instr i❱; ❰d❱; ret ⸩

/--
info: ⸨prog|
  foo:
  ret⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| ❰.label "foo"❱; ❰.instr <| .regular .W64 .W64 .ret false❱ ⸩

-- Test: label antiquotations (`x64_ident`)
variable (lbl : Kraken.Label)

/--
info: ⸨prog|
  ❰lbl❱:
  ret⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| ❰lbl❱: ret ⸩

/--
info: ⸨prog|
  jz ❰lbl❱⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| jz ❰lbl❱ ⸩

/--
info: ⸨prog|
  movq $❰lbl❱, %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| movq $❰lbl❱, %rax ⸩

/--
info: ⸨prog|
  movq $❰lbl❱+8, %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| movq $❰lbl❱+8, %rax ⸩

/--
info: ⸨prog|
  movq $❰lbl❱-8, %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| movq $❰lbl❱-8, %rax ⸩

/--
info: ⸨prog|
  lea ❰lbl❱(%rip), %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| leaq ❰lbl❱(%rip), %rax ⸩

/--
info: ⸨prog|
  movq ❰lbl❱+8(%rip), %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| movq ❰lbl❱+8(%rip), %rax ⸩

/--
info: ⸨prog|
  movq ❰lbl❱-8(%rax, %rcx, 4), %rdx⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| movq ❰lbl❱-8(%rax, %rcx, 4), %rdx ⸩

/--
info: ⸨prog|
  movq ❰lbl❱+8, %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| movq ❰lbl❱+8, %rax ⸩

/--
info: ⸨prog|
  .long ❰lbl❱-start⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| .long ❰lbl❱ - start ⸩

/--
error: Type mismatch
  r
has type
  Reg w
but is expected to have type
  Kraken.Label
-/
#guard_msgs in
#check ⸨prog| jz ❰r❱ ⸩

-- Test: `Int64` / `ConstExpr` antiquotations (`x64_const` and `x64_operand`)
variable (imm : Int64) (ce : ConstExpr)

/--
info: ⸨prog|
  movq $❰imm❱, %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| mov $❰imm❱, %rax ⸩

/--
info: ⸨prog|
  movq $❰imm❱, %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| mov ❰imm❱, %rax ⸩

/--
info: ⸨prog|
  movl $❰imm❱, %eax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| mov ❰imm❱, %eax ⸩

/--
info: ⸨prog|
  pushq $❰imm❱⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| push ❰imm❱ ⸩

/--
info: ⸨prog|
  movq ❰imm❱(%rsp), %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| movq ❰imm❱(%rsp), %rax ⸩

/--
info: ⸨prog|
  movq ❰imm❱(%rip), %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| movq ❰imm❱(%rip), %rax ⸩

/--
info: ⸨prog|
  movq $❰ce❱, %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| mov $❰ce❱, %rax ⸩

end antiquotations

-- Test: flag control instructions (`cld`/`std`), string parser and `⸨prog| ⸩` syntax
/--
info: ⸨prog|
  cld
  std⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
cld
std
⸩

/--
info: ⸨prog|
  cld
  std⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| cld; std ⸩

-- Test: accumulator sign extension, whose mnemonic fixes the operation size
/--
info: ⸨prog|
  cbtw
  cwtl
  cltq
  cwtd
  cltd
  cqto⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| cbtw; cwtl; cltq; cwtd; cltd; cqto ⸩

#guard ⸨instr| cbtw ⸩ = Instr.regular .W64 .W16 .cbw false
#guard ⸨instr| cqto ⸩ = Instr.regular .W64 .W64 .cwd false

-- Test: the Intel spellings of the accumulator sign extensions
#guard ⸨prog| cbw; cwde; cdqe; cwd; cdq; cqo ⸩ = ⸨prog| cbtw; cwtl; cltq; cwtd; cltd; cqto ⸩

-- Test: `ud2`, `hlt`, `endbr64` and `mfence`, which have no operands
/--
info: ⸨prog|
  endbr64
  mfence
  hlt
  ud2⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| endbr64; mfence; hlt; ud2 ⸩

#guard ⸨instr| ud2 ⸩ = Instr.regular .W64 .W64 .ud2 false

-- Test: `jrcxz`/`jecxz`/`jcxz` pick the address size from the mnemonic
/--
info: ⸨prog|
  jrcxz l
  jecxz l
  jcxz l⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| jrcxz l; jecxz l; jcxz l ⸩

section
variable (lbl : Kraken.Label)

/--
info: ⸨prog|
  jrcxz ❰lbl❱
  jecxz ❰lbl❱
  jcxz ❰lbl❱⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| jrcxz ❰lbl❱; jecxz ❰lbl❱; jcxz ❰lbl❱ ⸩
end

section string_instructions

run_meta do
  assert! ← [
    ⸨prog|
movsb
movsq
rep movsb
rep movsl
stosw
rep stosb
rep stosq
⸩,
    ⸨prog|
addr32 movsb
addr32 rep movsq
addr32 stosl
addr32 rep stosw
⸩
  ].allM agreesWithCombinatorParser

#guard ⸨instr| addr32 rep movsb ⸩ = Instr.regular .W32 .W8 (.movs true) false
#guard ⸨instr| stosq ⸩ = Instr.regular .W64 .W64 (.stos false) false

/--
info: ⸨prog|
  rep movsb
  movsq
  addr32 rep stosl
  addr32 stosw⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  rep movsb
  movsq
  addr32 rep stosl
  addr32 stosw
⸩

end string_instructions

section lock_prefix

#guard ⸨instr| lock addq $1, (%rsp) ⸩ =
  Instr.regular .W64 .W64 (.add (.mem ⟨some (.reg .rsp), none, .int64 0, none⟩) (.imm (.int64 1))) true
#guard ⸨instr| lock xadd %eax, (%rsp) ⸩ ≠ ⸨instr| xadd %eax, (%rsp) ⸩

/--
info: ⸨prog|
  lock addq $1, (%rsp)
  lock xadd %eax, 8(%rsp)
  lock cmpxchg %rcx, (%rdi)
  lock cmpxchg16b (%rsi)
  lock xchgq %rax, (%rsp)
  lock btcl %eax, (%rsp)⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  lock addq $1, (%rsp)
  lock xaddl %eax, 8(%rsp)
  lock cmpxchg %rcx, (%rdi)
  lock cmpxchg16b (%rsi)
  lock xchg (%rsp), %rax
  lock btcl %eax, (%rsp)
⸩

end lock_prefix

section encodings

-- The SDM's recommended multi-byte NOPs read as `nop N` of their length.
#guard ⸨prog|
  data16 nop
  nopl (%rax)
  {disp8} nopl 0(%rax)
  {disp8} nopl 0(%rax, %rax, 1)
  {disp8} nopw 0(%rax, %rax, 1)
  {disp32} nopl 0(%rax)
  {disp32} nopl 0(%rax, %rax, 1)
  {disp32} nopw 0(%rax, %rax, 1)
⸩ = [2, 3, 4, 5, 6, 7, 8, 9].map (fun n => .instr (.regular .W64 .W64 (.nop n) false))

/-- error: not one of the SDM's recommended multi-byte NOPs -/
#guard_msgs in
#check ⸨prog| {disp8} nopw (%rax) ⸩

/-- error: not one of the SDM's recommended multi-byte NOPs -/
#guard_msgs in
#check ⸨prog| {disp8} nopl 0(%eax) ⸩

-- Other pseudo-prefixes choose an encoding only.
#guard ⸨instr| {disp32} movl 8(%rax), %eax ⸩ = ⸨instr| movl 8(%rax), %eax ⸩

-- `addr32` gives 32-bit addressing to an absolute address, which shows no address width; `%eip` is
-- the 32-bit `%rip`.
#guard ⸨instr| addr32 movq 16, %rax ⸩ =
  Instr.regular .W32 .W64 (.mov (.reg .rax) (.mem { base := none, idx := none, disp := .int64 16 })) false
#guard ⸨instr| movq 16, %rax ⸩ =
  Instr.regular .W64 .W64 (.mov (.reg .rax) (.mem { base := none, idx := none, disp := .int64 16 })) false
#guard ⸨instr| movq 8(%eip), %rax ⸩ =
  Instr.regular .W32 .W64 (.mov (.reg .rax) (.mem { base := some .rip, idx := none, disp := .int64 8 })) false
#guard ⸨instr| addr32 movl (%eax), %ebx ⸩ = ⸨instr| movl (%eax), %ebx ⸩

/-- error: addr32 with 64-bit addressing -/
#guard_msgs in
#check ⸨prog| addr32 movq (%rax), %rbx ⸩

-- Branch targets relative to `.`, the start of the instruction, or to a label with an offset.
#guard ⸨instr| jmp .+7 ⸩ = Instr.regular .W64 .W64
  (.jmp (.rel (.sub (.add .before_current_instruction (.int64 7)) .after_current_instruction)) false) false
#guard ⸨instr| call foo-8 ⸩ = Instr.regular .W64 .W64
  (.call (.rel (.sub (.sub (.label "foo") (.int64 8)) .after_current_instruction)) false) false

/--
info: ⸨prog|
  addr32 movq 16, %rax
  movq 8(%eip), %rax
  addr32 stosl
  jmp .+7
  call foo-8
  jmp .⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  addr32 movq 16, %rax
  movq 8(%eip), %rax
  addr32 stosl
  jmp .+7
  call foo-8
  jmp .
⸩

end encodings

section sse_and_vex

run_meta do
  assert! ← [
    ⸨prog|
movdqu (%rsp), %xmm0
movdqa %xmm1, 16(%rsp)
paddd (%rax), %xmm2
pshufb %xmm3, %xmm4
⸩,
    ⸨prog|
pshufd $0x1b, %xmm5, %xmm6
palignr $8, (%rsp), %xmm7
pblendw $0xf0, %xmm8, %xmm9
⸩,
    ⸨prog|
vmovdqu (%rsp), %ymm0
vmovd %eax, %xmm0
vmovd %xmm1, 16(%rsp)
vmovq %rax, %xmm0
vmovq %xmm3, %xmm2
vmovq %xmm1, 24(%rsp)
vzeroupper
⸩,
    ⸨prog|
seto %al
setno %bl
sets %cl
setns %dl
setp %sil
setnp %dil
setge %r8b
setg %r9b
⸩,
    ⸨prog|
sha256rnds2 %xmm0, %xmm2, %xmm1
sha256rnds2 (%rax), %xmm3
sha256rnds2 %xmm0, %xmm4
sha256msg1 %xmm4, %xmm5
sha256msg2 16(%rsp), %xmm6
⸩,
    ⸨prog|
vmovdqu32 (%rsp), %zmm0
vmovdqa32 %zmm1, 64(%rsp)
vpaddd %zmm2, %zmm3, %zmm4
vpaddd (%rax), %ymm5, %ymm6
vprord $7, %zmm7, %zmm8
vpsrld $3, %xmm9, %xmm10
vpternlogd $0xca, %zmm11, %zmm12, %zmm13
vpternlogd $0x96, 64(%rsp), %zmm14, %zmm31
⸩,
    ⸨prog|
vpshufb %zmm0, %zmm1, %zmm2
vpshufb (%rax), %ymm3, %ymm4
vshufps $0x44, %zmm5, %zmm6, %zmm7
vshufps $0xdd, 64(%rsp), %xmm8, %xmm9
vpermi2q %zmm10, %zmm11, %zmm12
vpermi2d (%rsp), %zmm13, %zmm24
vinserti64x4 $1, %ymm14, %zmm15, %zmm16
vinserti64x4 $0, 32(%rsp), %zmm17, %zmm18
⸩
  ].allM agreesWithCombinatorParser

/-- error: vmovd takes no two xmm operands -/
#guard_msgs in
#check ⸨prog| vmovd %xmm0, %xmm1 ⸩

#guard ⸨instr| xorps %xmm0, %xmm0 ⸩ = Instr.avx .W64 .W128 (.xorps (.avx (.xmm .mm0)) (.avx (.xmm .mm0)))
#guard ⸨instr| andnpd (%rax), %xmm1 ⸩ =
  Instr.avx .W64 .W128 (.andnpd (.avx (.xmm .mm1)) (.mem { base := some (.reg .rax), idx := none }))
#guard ⸨instr| pandn %xmm2, %xmm3 ⸩ = Instr.avx .W64 .W128 (.pandn (.avx (.xmm .mm3)) (.avx (.xmm .mm2)))

run_meta do
  unless ← agreesWithCombinatorParser ⸨prog|
andps %xmm0, %xmm1
andpd (%rsp), %xmm2
andnps %xmm3, %xmm4
andnpd 16(%rax), %xmm5
orps %xmm6, %xmm7
orpd %xmm8, %xmm9
xorps %xmm0, %xmm0
xorpd (%rsp), %xmm15
pand %xmm1, %xmm2
pandn (%rsp), %xmm3
por %xmm4, %xmm5
pxor %xmm6, %xmm6
⸩ do throwError "SSE bitwise operations disagree with the combinator parser"

/--
info: ⸨prog|
  andps %xmm0, %xmm1
  andpd (%rsp), %xmm2
  andnps %xmm3, %xmm4
  andnpd 16(%rax), %xmm5
  orps %xmm6, %xmm7
  orpd %xmm8, %xmm9
  xorps %xmm0, %xmm0
  xorpd %xmm10, %xmm11
  pand %xmm1, %xmm2
  pandn (%rsp), %xmm3
  por %xmm4, %xmm5
  pxor %xmm6, %xmm6⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  andps %xmm0, %xmm1
  andpd (%rsp), %xmm2
  andnps %xmm3, %xmm4
  andnpd 16(%rax), %xmm5
  orps %xmm6, %xmm7
  orpd %xmm8, %xmm9
  xorps %xmm0, %xmm0
  xorpd %xmm10, %xmm11
  pand %xmm1, %xmm2
  pandn (%rsp), %xmm3
  por %xmm4, %xmm5
  pxor %xmm6, %xmm6
⸩

/-- error: the implicit operand of sha256rnds2 is %xmm0 -/
#guard_msgs in
#check ⸨prog| sha256rnds2 %xmm1, %xmm2, %xmm3 ⸩

/-- error: type error: w128 != w256 -/
#guard_msgs in
#check ⸨prog| sha256msg1 %ymm1, %ymm2 ⸩

-- An operation width other than the SHA operands' 128 bits is not canonical and prints as a term.
/--
info: ⸨prog|
  ❰Directive.instr
      (avx Width.W64 AvxWidth.W256
        (AvxOperation.sha256msg1 ↑(⸨reg| %xmm1 ⸩) ↑(⸨reg| %xmm2 ⸩)))❱⸩ : List _root_.Directive
-/
#guard_msgs in
#check ([.instr (.avx .W64 .W256 (.sha256msg1 (.avx (.xmm .mm1)) (.avx (.xmm .mm2))))] : Program)

/-- error: type error: w256 != w512 -/
#guard_msgs in
#check ⸨prog| vinserti64x4 $1, %zmm14, %zmm15, %zmm16 ⸩

/--
info: ⸨prog|
  vmovd %eax, %xmm0
  vmovq %xmm0, 24(%rsp)
  pshufd $27, %xmm5, %xmm6
  vzeroupper
  sha256rnds2 %xmm0, %xmm2, %xmm1
  sha256msg1 %xmm4, %xmm5
  sha256msg2 16(%rsp), %xmm6
  vmovdqu32 (%rsp), %zmm0
  vmovdqa32 %zmm1, 64(%rsp)
  vpaddd %zmm2, %zmm3, %zmm4
  vprord $7, %zmm7, %zmm8
  vpsrld $3, %xmm9, %xmm10
  vpternlogd $202, %zmm11, %zmm12, %zmm13
  vpermi2q %zmm10, %zmm11, %zmm12
  vinserti64x4 $1, 32(%rsp), %zmm15, %zmm16⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  vmovd %eax, %xmm0
  vmovq %xmm0, 24(%rsp)
  pshufd $0x1b, %xmm5, %xmm6
  vzeroupper
  sha256rnds2 %xmm0, %xmm2, %xmm1
  sha256msg1 %xmm4, %xmm5
  sha256msg2 16(%rsp), %xmm6
  vmovdqu32 (%rsp), %zmm0
  vmovdqa32 %zmm1, 64(%rsp)
  vpaddd %zmm2, %zmm3, %zmm4
  vprord $7, %zmm7, %zmm8
  vpsrld $3, %xmm9, %xmm10
  vpternlogd $0xca, %zmm11, %zmm12, %zmm13
  vpermi2q %zmm10, %zmm11, %zmm12
  vinserti64x4 $1, 32(%rsp), %zmm15, %zmm16
⸩

variable (rest : List _root_.Directive) in
/--
info: ⸨prog|
    addq $1, %rax⸩ ++
  rest : List (Kraken.Directive Instr ConstExpr)
-/
#guard_msgs in
#check (⸨dir| addq $1, %rax ⸩ :: rest)

-- `movq` and `movd` are SSE moves when an operand is an xmm register, and `movsd` with operands is
-- the scalar double move, not the string move `movsl`.
#guard ⸨instr| movq %rax, %rbx ⸩ = Instr.regular .W64 .W64 (.mov (.reg .rbx) (.reg .rax)) false
#guard ⸨instr| movq %rax, %xmm0 ⸩ = Instr.avx .W64 .W128 (.movIn .W64 (.xmm .mm0) (.reg .rax))
#guard ⸨instr| movq (%rsp), %xmm0 ⸩ =
  Instr.avx .W64 .W128 (.movIn .W64 (.xmm .mm0) (.mem ⟨some (.reg .rsp), none, .int64 0, none⟩))
#guard ⸨instr| movq %xmm1, %xmm0 ⸩ = Instr.avx .W64 .W128 (.movq (.xmm .mm0) (.xmm .mm1))
#guard ⸨instr| movd %xmm1, %eax ⸩ = Instr.avx .W64 .W128 (.movOut .W32 (.reg .eax) (.xmm .mm1))
#guard ⸨instr| movsd %xmm1, %xmm0 ⸩ = Instr.avx .W64 .W128 (.movsd (.avx (.xmm .mm0)) (.avx (.xmm .mm1)))
#guard ⸨instr| movsl ⸩ = Instr.regular .W64 .W32 (.movs false) false
#guard ⸨instr| movapd %xmm1, %xmm0 ⸩ = Instr.avx .W64 .W128 (.movapd (.avx (.xmm .mm0)) (.avx (.xmm .mm1)))

/-- error: movd takes no two xmm operands -/
#guard_msgs in
#check ⸨prog| movd %xmm0, %xmm1 ⸩

/--
info: ⸨prog|
  movd %eax, %xmm0
  movq %xmm1, (%rsp)
  movq %xmm2, %xmm3
  movss 4(%rsp), %xmm4
  movsd %xmm5, %xmm6
  movapd %xmm7, 16(%rsp)⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  movd %eax, %xmm0
  movq %xmm1, (%rsp)
  movq %xmm2, %xmm3
  movss 4(%rsp), %xmm4
  movsd %xmm5, %xmm6
  movapd %xmm7, 16(%rsp)
⸩

-- SSE scalar floating point: the destination is an xmm register, and the integer width of
-- `cvtsi2ss`/`cvtsi2sd` comes from the register or the suffix.
#guard ⸨instr| addsd %xmm2, %xmm1 ⸩ = Instr.avx .W64 .W128 (.addsd (.xmm .mm1) (.avx (.xmm .mm2)))
#guard ⸨instr| sqrtss (%rsp), %xmm0 ⸩ =
  Instr.avx .W64 .W128 (.sqrtss (.xmm .mm0) (.mem ⟨some (.reg .rsp), none, .int64 0, none⟩))
#guard ⸨instr| ucomisd %xmm1, %xmm0 ⸩ = Instr.avx .W64 .W128 (.ucomisd (.xmm .mm0) (.avx (.xmm .mm1)))
#guard ⸨instr| cvtsi2sd %eax, %xmm0 ⸩ = Instr.avx .W64 .W128 (.cvtsi2sd .W32 (.xmm .mm0) (.reg .eax))
#guard ⸨instr| cvtsi2ssq (%rsp), %xmm0 ⸩ =
  Instr.avx .W64 .W128 (.cvtsi2ss .W64 (.xmm .mm0) (.mem ⟨some (.reg .rsp), none, .int64 0, none⟩))
#guard ⸨instr| cvttsd2si %xmm0, %eax ⸩ = Instr.avx .W64 .W128 (.cvttsd2si .W32 .eax (.avx (.xmm .mm0)))
#guard ⸨instr| cvttss2siq %xmm0, %rax ⸩ = Instr.avx .W64 .W128 (.cvttss2si .W64 .rax (.avx (.xmm .mm0)))

/-- error: could not infer operand width -/
#guard_msgs in
#check ⸨prog| cvtsi2sd (%rax), %xmm0 ⸩

/-- error: type error: w128 != w256 -/
#guard_msgs in
#check ⸨prog| addsd %xmm0, %ymm1 ⸩

/--
info: ⸨prog|
  addss %xmm0, %xmm1
  maxsd 8(%rsp), %xmm2
  cvtsd2ss %xmm3, %xmm4
  comiss (%rax), %xmm5
  cvtsi2sdq %rax, %xmm6
  cvtsi2ssl (%rsp), %xmm7
  cvttsd2si %xmm8, %r9d⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  addss %xmm0, %xmm1
  maxsd 8(%rsp), %xmm2
  cvtsd2ss %xmm3, %xmm4
  comiss (%rax), %xmm5
  cvtsi2sd %rax, %xmm6
  cvtsi2ssl (%rsp), %xmm7
  cvttsd2si %xmm8, %r9d
⸩

-- FMA3 scalar fused multiply-adds take `src3, src2, dst`, with xmm registers `src2` and `dst`.
#guard ⸨instr| vfmadd231sd %xmm2, %xmm1, %xmm0 ⸩ =
  Instr.avx .W64 .W128 (.vfmadd231sd (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2)))
#guard ⸨instr| vfnmsub132ss 4(%rsp), %xmm3, %xmm4 ⸩ =
  Instr.avx .W64 .W128 (.vfnmsub132ss (.xmm .mm4) (.xmm .mm3) (.mem ⟨some (.reg .rsp), none, .int64 4, none⟩))

/-- error: type error: w128 != w256 -/
#guard_msgs in
#check ⸨prog| vfmadd213ss %xmm0, %ymm1, %xmm2 ⸩

/--
info: ⸨prog|
  vfmadd132ss %xmm0, %xmm1, %xmm2
  vfmsub213sd 8(%rsp), %xmm3, %xmm4
  vfnmadd231ss (%rax), %xmm5, %xmm6
  vfnmsub132sd %xmm7, %xmm8, %xmm9⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  vfmadd132ss %xmm0, %xmm1, %xmm2
  vfmsub213sd 8(%rsp), %xmm3, %xmm4
  vfnmadd231ss (%rax), %xmm5, %xmm6
  vfnmsub132sd %xmm7, %xmm8, %xmm9
⸩

end sse_and_vex

section prefetch_instructions

#guard ⸨prog|
    prefetcht0 (%rax)
    prefetcht1 64(%rsi, %rcx, 4)
    prefetcht2 (%eax)
    prefetchnta sym(%rip)
    prefetcht0 16(, %rdx, 8)
    prefetchnta 4096
  ⸩ = [
    .instr (.regular .W64 .W64 (.prefetch .t0 ⟨some (.reg .rax), none, .int64 0, none⟩) false),
    .instr (.regular .W64 .W64
      (.prefetch .t1 ⟨some (.reg .rsi), some ⟨.rcx, .W32⟩, .int64 64, none⟩) false),
    .instr (.regular .W32 .W64 (.prefetch .t2 ⟨some (.reg .rax), none, .int64 0, none⟩) false),
    .instr (.regular .W64 .W64
      (.prefetch .nta ⟨some .rip, none, .sub (.label "sym") .after_current_instruction, none⟩) false),
    .instr (.regular .W64 .W64 (.prefetch .t0 ⟨none, some ⟨.rdx, .W64⟩, .int64 16, none⟩) false),
    .instr (.regular .W64 .W64 (.prefetch .nta ⟨none, none, .int64 4096, none⟩) false)
  ]

run_meta do
  let p : Program := ⸨prog|
    prefetcht0 (%rax)
    prefetcht1 64(%rsi, %rcx, 4)
    prefetcht2 (%eax)
    prefetchnta sym(%rip)
    prefetcht0 16(, %rdx, 8)
    prefetchnta 4096
  ⸩
  assert! ← agreesWithCombinatorParser p
  let printed := (← PrettyPrinter.ppExpr (toExpr p)).pretty
  assert! printed == "⸨prog|\n  prefetcht0 (%rax)\n  prefetcht1 64(%rsi, %rcx, 4)\n  prefetcht2 (%eax)\n  prefetchnta sym(%rip)\n  prefetcht0 16(, %rdx, 8)\n  prefetchnta 4096⸩"

end prefetch_instructions

#guard ⸨instr| divq %rcx ⸩ = Instr.regular .W64 .W64 (.div (.reg (.low .rcx .W64))) false
#guard ⸨instr| idivb 8(%rsp) ⸩ = Instr.regular .W64 .W8 (.idiv (.mem { base := some (.reg .rsp), idx := none, disp := .int64 8 })) false
#guard ⸨instr| idiv %r9w ⸩ = Instr.regular .W64 .W16 (.idiv (.reg (.low .r9 .W16))) false

run_meta do
  let checkDelab (stx : TSyntax `term) (expected : String) : Elab.Term.TermElabM Unit := do
    let e ← Elab.Term.elabTerm stx none
    assert! (← PrettyPrinter.ppExpr e).pretty == expected
  Elab.Term.TermElabM.run' do
    checkDelab (← `(⸨prog| divq %rcx ⸩)) "⸨prog|\n  divq %rcx⸩"
    checkDelab (← `(⸨prog| idivb 8(%rsp) ⸩)) "⸨prog|\n  idivb 8(%rsp)⸩"
    checkDelab (← `(⸨prog| idiv %r9w ⸩)) "⸨prog|\n  idivw %r9w⸩"
  assert! ← [⸨prog|
    divq %rcx
    divl %eax
    divw 8(%rsp)
    divb %ah
    idivq (%rsp)
    idiv %r9w
    idivb 8(%rsp)
  ⸩].allM agreesWithCombinatorParser
  for text in ["divq %esi", "divl %rsi", "idivq %esi", "idivw %al"] do
    let accepted ← try
      let _ ← Kraken.X64.Parser.Meta.parse text
      pure true
    catch _ => pure false
    assert! !accepted

end Tests
