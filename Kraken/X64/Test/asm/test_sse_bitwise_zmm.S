# Test: legacy SSE bitwise operations on an xmm register keep bits 256 to 511 of the zmm register
# Requires: avx512f

# The stack is filled with 0xff, so these loads set every bit of zmm0 to zmm11.
subq $0x80, %rsp
vmovdqu32 64(%rsp), %zmm0
vmovdqu32 64(%rsp), %zmm1
vmovdqu32 64(%rsp), %zmm2
vmovdqu32 64(%rsp), %zmm3
vmovdqu32 64(%rsp), %zmm4
vmovdqu32 64(%rsp), %zmm5
vmovdqu32 64(%rsp), %zmm6
vmovdqu32 64(%rsp), %zmm7
vmovdqu32 64(%rsp), %zmm8
vmovdqu32 64(%rsp), %zmm9
vmovdqu32 64(%rsp), %zmm10
vmovdqu32 64(%rsp), %zmm11
movq $0x1122334455667788, %rax
movq %rax, 0(%rsp)
movq %rax, 8(%rsp)

andps (%rsp), %xmm0
andpd (%rsp), %xmm1
pand (%rsp), %xmm2
andnps (%rsp), %xmm3
andnpd (%rsp), %xmm4
pandn (%rsp), %xmm5
orps (%rsp), %xmm6
orpd (%rsp), %xmm7
por (%rsp), %xmm8
xorps %xmm9, %xmm9
xorpd (%rsp), %xmm10
pxor (%rsp), %xmm11

addq $0x80, %rsp
