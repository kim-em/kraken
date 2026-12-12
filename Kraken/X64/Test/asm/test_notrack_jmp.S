# Undefined flags: cf, pf, af, zf, sf, of
leaq label(%rip), %rcx
notrack jmp *%rcx
addq $1, %rax
label:
movl $0, %ecx
