# Undefined flags: cf, pf, af, zf, sf, of
leaq label(%rip), %rcx
movq %rcx, -8(%rsp)
notrack call *-8(%rsp)
addq $1, %rax
label:
addq $8, %rsp
movl $0, %ecx
