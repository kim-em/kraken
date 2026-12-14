# Test: vfnmsub{132,213,231}{ss,sd} compute -(dst * src3) - src2 (132),
# -(src2 * dst) - src3 (213) and -(src2 * src3) - dst (231) on the low 32 or 64 bits,
# with src3 an xmm register or memory (dst = 2, src2 = 3, src3 = 5); they keep bits 32 or 64
# to 127 of dst (not of src2) and clear bits 128 and up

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

# vfnmsub132ss: -(2 * 5) - 3 = -13
movq $0x55aa55aa40000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm0
movq $0x66bb66bb40400000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x77cc77cc40a00000, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfnmsub132ss %xmm13, %xmm12, %xmm0

# vfnmsub213ss: -(3 * 2) - 5 = -11
movq $0x55aa55aa40000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm1
movq $0x66bb66bb40400000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x77cc77cc40a00000, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfnmsub213ss %xmm13, %xmm12, %xmm1

# vfnmsub231ss: -(3 * 5) - 2 = -17
movq $0x55aa55aa40000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm2
movq $0x66bb66bb40400000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x77cc77cc40a00000, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfnmsub231ss %xmm13, %xmm12, %xmm2

# vfnmsub132sd: -(2 * 5) - 3 = -13
movq $0x4000000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm3
movq $0x4008000000000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x4014000000000000, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfnmsub132sd %xmm13, %xmm12, %xmm3

# vfnmsub213sd: -(3 * 2) - 5 = -11
movq $0x4000000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm4
movq $0x4008000000000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x4014000000000000, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfnmsub213sd %xmm13, %xmm12, %xmm4

# vfnmsub231sd: -(3 * 5) - 2 = -17
movq $0x4000000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm5
movq $0x4008000000000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x4014000000000000, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfnmsub231sd %xmm13, %xmm12, %xmm5

# vfnmsub132ss from memory: -(2 * 5) - 3 = -13
movq $0x55aa55aa40000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm6
movq $0x66bb66bb40400000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x77cc77cc40a00000, %rax
movq %rax, 32(%rsp)
vfnmsub132ss 32(%rsp), %xmm12, %xmm6

# vfnmsub213ss from memory: -(3 * 2) - 5 = -11
movq $0x55aa55aa40000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm7
movq $0x66bb66bb40400000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x77cc77cc40a00000, %rax
movq %rax, 32(%rsp)
vfnmsub213ss 32(%rsp), %xmm12, %xmm7

# vfnmsub231ss from memory: -(3 * 5) - 2 = -17
movq $0x55aa55aa40000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm8
movq $0x66bb66bb40400000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x77cc77cc40a00000, %rax
movq %rax, 32(%rsp)
vfnmsub231ss 32(%rsp), %xmm12, %xmm8

# vfnmsub132sd from memory: -(2 * 5) - 3 = -13
movq $0x4000000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm9
movq $0x4008000000000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x4014000000000000, %rax
movq %rax, 32(%rsp)
vfnmsub132sd 32(%rsp), %xmm12, %xmm9

# vfnmsub213sd from memory: -(3 * 2) - 5 = -11
movq $0x4000000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm10
movq $0x4008000000000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x4014000000000000, %rax
movq %rax, 32(%rsp)
vfnmsub213sd 32(%rsp), %xmm12, %xmm10

# vfnmsub231sd from memory: -(3 * 5) - 2 = -17
movq $0x4000000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm11
movq $0x4008000000000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x4014000000000000, %rax
movq %rax, 32(%rsp)
vfnmsub231sd 32(%rsp), %xmm12, %xmm11

addq $0x40, %rsp
