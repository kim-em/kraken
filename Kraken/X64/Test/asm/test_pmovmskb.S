# Test: pmovmskb gathers the top bit of each byte, and clears the rest of the destination

subq $0x10, %rsp
movq $0x80017f00ff8081fe, %rax
movq %rax, 0(%rsp)
movq $0x00ff00ff7f807f80, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm0

movq $-1, %rcx
pmovmskb %xmm0, %ecx
movq $-1, %rdx
pmovmskb %xmm0, %rdx
movq $0, 0(%rsp)
movq $0, 8(%rsp)
movdqu 0(%rsp), %xmm1
movq $-1, %r9
pmovmskb %xmm1, %r9d

addq $0x10, %rsp
