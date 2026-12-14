# Test: a NaN operand of a scalar fused multiply-add gives that NaN, quieted, with its own sign
# even where the operation negates it; the first NaN of the two factors and then the addend wins,
# a signalling NaN not taking precedence; 0 * inf and inf - inf with no NaN give the default NaN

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

# 1 * 2 - qNaN gives the qNaN, not negated
movq $0x7ff8000000000aaa, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm0
movq $0x3ff0000000000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x4000000000000000, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfmsub231sd %xmm13, %xmm12, %xmm0

# -(-qNaN * 1) + 2 gives the negative qNaN, not negated
movq $0xfff8000000000bbb, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm1
movq $0x4000000000000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x3ff0000000000000, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfnmadd132sd %xmm13, %xmm12, %xmm1

# -(2 * 1) - sNaN gives the sNaN quieted, 0x7fc00001
movq $0x55aa55aa3f800000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm2
movq $0x66bb66bb40000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x77cc77cc7f800001, %rax
movq %rax, 32(%rsp)
vfnmsub213ss 32(%rsp), %xmm12, %xmm2

# -(-sNaN * 2) - 1 gives the negative sNaN quieted, 0xffc00abc
movq $0x55aa55aa3f800000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm3
movq $0x66bb66bbff800abc, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x77cc77cc40000000, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfnmsub231ss %xmm13, %xmm12, %xmm3

# 132 with three NaNs: dst, the first factor
movq $0x7ff8000000000aaa, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm4
movq $0xfff8000000000bbb, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x7ff8000000000ccc, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfmadd132sd %xmm13, %xmm12, %xmm4

# 213 with three NaNs: src2, the first factor
movq $0x7ff8000000000aaa, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm5
movq $0xfff8000000000bbb, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x7ff8000000000ccc, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfmadd213sd %xmm13, %xmm12, %xmm5

# 231 with three NaNs: src2, the first factor
movq $0x7ff8000000000aaa, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm6
movq $0xfff8000000000bbb, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x7ff8000000000ccc, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfmadd231sd %xmm13, %xmm12, %xmm6

# 231 with NaNs in the addend dst and the factor src3: src3
movq $0x7ff8000000000aaa, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm7
movq $0x3ff0000000000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x7ff8000000000ccc, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfmsub231sd %xmm13, %xmm12, %xmm7

# 132 with a qNaN addend src2 and an sNaN factor src3: src3, quieted
movq $0x3ff0000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm8
movq $0xfff8000000000bbb, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x7ff0000000000ccc, %rax
movq %rax, 32(%rsp)
vfmadd132sd 32(%rsp), %xmm12, %xmm8

# 0 * inf + qNaN gives the qNaN
movq $0x7ff8000000000aaa, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm9
movq $0x0000000000000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x7ff0000000000000, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfmadd231sd %xmm13, %xmm12, %xmm9

# 0 * inf - 1 gives the default NaN
movq $0x3ff0000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm10
movq $0x0000000000000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x7ff0000000000000, %rax
movq %rax, 32(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 40(%rsp)
movdqu 32(%rsp), %xmm13
vfmsub231sd %xmm13, %xmm12, %xmm10

# -(inf * 1) + inf gives the default NaN
movq $0x3ff0000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm11
movq $0x7ff0000000000000, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movdqu 16(%rsp), %xmm12
movq $0x7ff0000000000000, %rax
movq %rax, 32(%rsp)
vfnmadd213sd 32(%rsp), %xmm12, %xmm11

addq $0x40, %rsp
