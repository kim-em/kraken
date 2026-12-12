# Undefined flags: of, sf, af, pf

# Test bit test and reset instruction
# Tests: btrw, btrl, btrq (register/memory, immediate/register bit index, CF and ZF preservation)

# ----- 64-bit btrq with immediate and register bit index -----
xorq %rax, %rax                  # ZF = 1
movq $0x0000000000000018, %rbx
btrq $3, %rbx                    # clears bit 3: rbx = 0x10, CF = 1, ZF preserved (1)
movq $67, %rcx                   # 67 mod 64 = 3
btrq %rcx, %rbx                  # bit 3 already clear: rbx = 0x10, CF = 0, ZF preserved (1)

# ----- 32-bit btrl (clears upper 32 bits on reg) -----
movq $0xFFFFFFFF00000001, %rdx
btrl $0, %edx                    # edx = 0 (upper 32 cleared), CF = 1

# ----- 16-bit btrw (preserves upper 48 bits on reg) -----
movq $0x112233445566FFFF, %rsi
btrw $15, %si                    # si = 0x7FFF, CF = 1

# ----- Memory bit-string indexing with register bit offset -----
pushq $-1                        # 8(%rsp)
pushq $-1                        # 0(%rsp)
movq $37, %rcx                   # word 1 (byte +4), bit 5 in 32-bit mode
btrl %ecx, (%rsp)                # clears bit 5 of 4(%rsp), i.e. bit 37 of 0(%rsp), CF = 1
movq $-1, %rcx                   # word -1 (byte -8), bit 63 in 64-bit mode
btrq %rcx, 8(%rsp)               # clears bit 63 of 0(%rsp), CF = 1
btrq $37, (%rsp)                 # bit 37 already clear, CF = 0
popq %rdi                        # rdi = 0x7FFFFFDFFFFFFFFF
popq %r8                         # r8 = -1
