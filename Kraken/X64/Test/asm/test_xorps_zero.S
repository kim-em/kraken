# Test: xorps, xorpd and pxor of a register with itself clear bits 0 to 127, keeping bits 128 and up

# The stack is filled with 0xff, so these loads set every bit of ymm0 to ymm2, a NaN in every lane.
subq $0x20, %rsp
vmovdqu (%rsp), %ymm0
vmovdqu (%rsp), %ymm1
vmovdqu (%rsp), %ymm2

xorps %xmm0, %xmm0
xorpd %xmm1, %xmm1
pxor %xmm2, %xmm2

addq $0x20, %rsp
