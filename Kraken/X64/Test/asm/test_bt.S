# Undefined flags: of, sf, af, pf

# Test bit test instruction
# Tests: btw, btl, btq (register/memory, immediate/register bit index, CF and ZF preservation, no write)

# ----- 64-bit btq with immediate and register bit index -----
xorq %rax, %rax                  # ZF = 1
movq $0x0000000000000008, %rbx
btq $3, %rbx                     # bit 3 is 1: CF = 1, rbx unchanged, ZF preserved (1)
movq $66, %rcx                   # 66 mod 64 = 2
btq %rcx, %rbx                   # bit 2 is 0: CF = 0, ZF preserved (1)

# ----- 32-bit btl (leaves the upper 32 bits of the register alone) -----
movq $0xFFFFFFFF00000001, %rdx
btl $32, %edx                    # 32 mod 32 = 0: CF = 1, rdx unchanged

# ----- 16-bit btw -----
movq $0x1122334455668000, %rsi
btw $15, %si                     # CF = 1, rsi unchanged

# ----- Memory bit-string indexing with register bit offset -----
pushq $0x20                      # 8(%rsp)
pushq $-1                        # 0(%rsp)
movq $69, %rcx                   # word 2 (byte +8), bit 5 in 32-bit mode
btl %ecx, (%rsp)                 # reads bit 5 of 8(%rsp): CF = 1
movq $-1, %rcx                   # word -1 (byte -8), bit 63 in 64-bit mode
btq %rcx, 8(%rsp)                # reads bit 63 of 0(%rsp): CF = 1
btq $36, 8(%rsp)                 # 36 within 8(%rsp): CF = 0
popq %rdi                        # rdi = -1, unchanged
popq %r8                         # r8 = 0x20, unchanged
