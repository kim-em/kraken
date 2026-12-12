# Test: xorps, xorpd and pxor compute the bitwise XOR of 128 bits, keeping bits 128 and up
# of the destination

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

xorps %xmm6, %xmm0
xorps 16(%rsp), %xmm1
xorpd %xmm6, %xmm2
xorpd 16(%rsp), %xmm3
pxor %xmm6, %xmm4
pxor 16(%rsp), %xmm5

addq $0x40, %rsp
