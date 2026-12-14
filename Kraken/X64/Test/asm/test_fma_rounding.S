# Test: scalar fused multiply-adds round once, to nearest even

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

# (1 + 2^-30)^2 - (1 + 2^-29) = 2^-60, which a rounded product would lose
movq $0x3ff0000000800000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm0
movq $0x3ff0000000400000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x3ff0000000400000, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfmsub231sd %xmm13, %xmm12, %xmm0

# (1 + 2^-12)^2 - (1 + 2^-11) = 2^-24, which a rounded product would lose
movq $0x55aa55aa3f801000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm1
movq $0x66bb66bb3f800800, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x77cc77cc3f800800, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfmsub231ss %xmm13, %xmm12, %xmm1

# 2^-26 * 2^-27 + 1 is a tie, rounded to the even 1
movq $0x3e40000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm2
movq $0x3e50000000000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x3ff0000000000000, %rax
movq %rax, 32(%rsp)
vfmadd213sd 32(%rsp), %xmm12, %xmm2

# 2^-26 * 2^-27 + (1 + 2^-52) is a tie, rounded to the even 1 + 2^-51
movq $0x3e40000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm3
movq $0x3e50000000000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x3ff0000000000001, %rax
movq %rax, 32(%rsp)
vfmadd213sd 32(%rsp), %xmm12, %xmm3

# -((1 + 2^-12) * (1 - 2^-12)) + 1 = 2^-24 exactly
movq $0x55aa55aa3f800000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm4
movq $0x66bb66bb3f800800, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x77cc77cc3f7ff000, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfnmadd231ss %xmm13, %xmm12, %xmm4

# max * 2 + 0 overflows to inf
movq $0x7fefffffffffffff, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm5
movq $0x0000000000000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x4000000000000000, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfmadd132sd %xmm13, %xmm12, %xmm5

# -(2^-100 * 2^-30) - 0 is the subnormal -2^-130
movq $0x55aa55aa0d800000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm6
movq $0x66bb66bb00000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x77cc77cc30800000, %rax
movq %rax, 32(%rsp)
vfnmsub132ss 32(%rsp), %xmm12, %xmm6

addq $0x40, %rsp
