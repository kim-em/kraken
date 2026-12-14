# Test: the sign of an exact zero result of a scalar fused multiply-add, rounding to nearest: -0
# only when the product and the addend, after the instruction's negations, are both -0

subq $0x40, %rsp
# 32(%rsp) to 63(%rsp) still hold 0xff, so these loads set every bit of ymm0 to ymm13.
vmovdqu 32(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1
vmovdqu 32(%rsp), %ymm2
vmovdqu 32(%rsp), %ymm3
vmovdqu 32(%rsp), %ymm4
vmovdqu 32(%rsp), %ymm5
vmovdqu 32(%rsp), %ymm6
vmovdqu 32(%rsp), %ymm7
vmovdqu 32(%rsp), %ymm8
vmovdqu 32(%rsp), %ymm9
vmovdqu 32(%rsp), %ymm10
vmovdqu 32(%rsp), %ymm11
vmovdqu 32(%rsp), %ymm12
vmovdqu 32(%rsp), %ymm13

# 0 * 1 - 0 = +0
movq $0x0000000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm0
movq $0x0000000000000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x3ff0000000000000, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfmsub231sd %xmm13, %xmm12, %xmm0

# -(0 * 1) - 0 = -0
movq $0x0000000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm1
movq $0x0000000000000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x3ff0000000000000, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfnmsub231sd %xmm13, %xmm12, %xmm1

# -(0 * 1) + 0 = +0
movq $0x0000000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm2
movq $0x0000000000000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x3ff0000000000000, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfnmadd231sd %xmm13, %xmm12, %xmm2

# -(0 * 1) + -0 = -0
movq $0x8000000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm3
movq $0x0000000000000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x3ff0000000000000, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfnmadd231sd %xmm13, %xmm12, %xmm3

# -0 * 1 + -0 = -0
movq $0x8000000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm4
movq $0x8000000000000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x3ff0000000000000, %rax
movq %rax, 32(%rsp)
vfmadd231sd 32(%rsp), %xmm12, %xmm4

# 1 * 1 - 1 = +0
movq $0x55aa55aa3f800000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm5
movq $0x66bb66bb3f800000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x77cc77cc3f800000, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfmsub231ss %xmm13, %xmm12, %xmm5

# -(-0 * 0) - 0 = +0
movq $0x55aa55aa00000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm6
movq $0x66bb66bb80000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x77cc77cc00000000, %rax
movq %rax, 32(%rsp)
vfnmsub213ss 32(%rsp), %xmm12, %xmm6

# -(-0 * 1) - 0 = +0
movq $0x55aa55aa80000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm7
movq $0x66bb66bb00000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x77cc77cc3f800000, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfnmsub132ss %xmm13, %xmm12, %xmm7

addq $0x40, %rsp
