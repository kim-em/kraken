# Test: pcmpeqb sets each byte to all ones where the bytes are equal and to zero elsewhere

# The stack should be dqword-aligned (so all m128 ops are OK)
subq $0x20, %rsp
movq $0x0706050403020100, %rax
movq %rax, 0(%rsp)
movq $0x0f0e0d0c0b0a0908, %rax
movq %rax, 8(%rsp)
# Equal in bytes 0, 3, 8 and 15; byte 7 differs only in its top bit.
movq $0x87ff00ff03ffff00, %rax
movq %rax, 16(%rsp)
movq $0x0fffffffffffff08, %rax
movq %rax, 24(%rsp)

movdqa 0(%rsp), %xmm0
movdqa 16(%rsp), %xmm1
pcmpeqb %xmm1, %xmm0
movdqa 0(%rsp), %xmm2
pcmpeqb 16(%rsp), %xmm2
movdqa %xmm1, %xmm3
pcmpeqb %xmm3, %xmm3

addq $0x20, %rsp
