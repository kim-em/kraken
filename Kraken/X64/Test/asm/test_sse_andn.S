# Test: andnps, andnpd and pandn compute (NOT dst) AND src on 128 bits, keeping bits 128 and up of
# the destination

subq $0x40, %rsp
movq $0x123456789abcdef0, %rax
movq %rax, 0(%rsp)
movq $0x00ff00ff0f0ff0f0, %rax
movq %rax, 8(%rsp)
movq $0xffffffff00000000, %rax
movq %rax, 16(%rsp)
movq $0x0f0f0f0f33333333, %rax
movq %rax, 24(%rsp)
# 32(%rsp) to 63(%rsp) still hold 0xff, so these loads set every bit of ymm0 to ymm6.
vmovdqu 32(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1
vmovdqu 32(%rsp), %ymm2
vmovdqu 32(%rsp), %ymm3
vmovdqu 32(%rsp), %ymm4
vmovdqu 32(%rsp), %ymm5
vmovdqu 32(%rsp), %ymm6
movdqa 16(%rsp), %xmm6
movdqa 0(%rsp), %xmm0
movdqa 0(%rsp), %xmm1
movdqa 0(%rsp), %xmm2
movdqa 0(%rsp), %xmm3
movdqa 0(%rsp), %xmm4
movdqa 0(%rsp), %xmm5

andnps %xmm6, %xmm0
andnps 16(%rsp), %xmm1
andnpd %xmm6, %xmm2
andnpd 16(%rsp), %xmm3
pandn %xmm6, %xmm4
pandn 16(%rsp), %xmm5

addq $0x40, %rsp
