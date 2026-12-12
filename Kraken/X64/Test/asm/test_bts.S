# Undefined flags: of, sf, af, pf

# Test bit test and set instruction
# Tests: btsw, btsl, btsq (register/memory, immediate/register bit index, CF and ZF preservation)

# ----- 64-bit btsq with immediate and register bit index -----
xorq %rax, %rax                  # ZF = 1
movq $0x0000000000000008, %rbx
btsq $3, %rbx                    # bit 3 already set: rbx = 8, CF = 1, ZF preserved (1)
movq $68, %rcx                   # 68 mod 64 = 4
btsq %rcx, %rbx                  # sets bit 4: rbx = 0x18, CF = 0, ZF preserved (1)

# ----- 32-bit btsl (clears upper 32 bits on reg) -----
movq $0xFFFFFFFF00000000, %rdx
btsl $31, %edx                   # edx = 0x80000000 (upper 32 cleared), CF = 0

# ----- 16-bit btsw (preserves upper 48 bits on reg) -----
movq $0x1122334455660000, %rsi
btsw $15, %si                    # si = 0x8000, CF = 0

# ----- Memory bit-string indexing with register bit offset -----
pushq $0                         # 8(%rsp)
pushq $0                         # 0(%rsp)
movq $37, %rcx                   # word 1 (byte +4), bit 5 in 32-bit mode
btsl %ecx, (%rsp)                # sets bit 5 of 4(%rsp), i.e. bit 37 of 0(%rsp), CF = 0
movq $-3, %rcx                   # word -1 (byte -2), bit 13 in 16-bit mode
btsw %cx, 8(%rsp)                # sets bit 13 of 6(%rsp), i.e. bit 61 of 0(%rsp), CF = 0
btsq $37, (%rsp)                 # bit 37 already set, CF = 1
popq %rdi                        # rdi = 0x2000002000000000
popq %r8                         # r8 = 0
