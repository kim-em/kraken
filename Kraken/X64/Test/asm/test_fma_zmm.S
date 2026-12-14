# Test: scalar fused multiply-adds on an xmm register clear bits 128 to 511 of the zmm register,
# including xmm16 to xmm31 (EVEX-encoded)
# Requires: avx512f

# The stack is filled with 0xff, so these loads set every bit of zmm0 to zmm3 and zmm16 to zmm23.
subq $0x80, %rsp
vmovdqu32 64(%rsp), %zmm0
vmovdqu32 64(%rsp), %zmm1
vmovdqu32 64(%rsp), %zmm2
vmovdqu32 64(%rsp), %zmm3
vmovdqu32 64(%rsp), %zmm16
vmovdqu32 64(%rsp), %zmm17
vmovdqu32 64(%rsp), %zmm18
vmovdqu32 64(%rsp), %zmm19
vmovdqu32 64(%rsp), %zmm20
vmovdqu32 64(%rsp), %zmm21
vmovdqu32 64(%rsp), %zmm22
vmovdqu32 64(%rsp), %zmm23
movq $0x3ff8000000000000, %rax
movq %rax, 0(%rsp)
movq $0x40000000, %rax
movq %rax, 8(%rsp)

vfmadd132sd (%rsp), %xmm1, %xmm0
vfmsub213ss 8(%rsp), %xmm3, %xmm2
vfnmadd231sd %xmm16, %xmm17, %xmm18
vfnmsub132ss %xmm19, %xmm20, %xmm21
vfmadd231ss 8(%rsp), %xmm22, %xmm23

addq $0x80, %rsp
