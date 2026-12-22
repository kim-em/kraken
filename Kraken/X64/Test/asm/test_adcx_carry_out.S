# Test: adcxq sets CF on a carry out and keeps OF, SF, ZF, AF and PF

movq $0x7FFFFFFFFFFFFFFF, %rax
addq $1, %rax                   # CF = 0, OF = SF = AF = PF = 1, ZF = 0

movq $-16, %rbx
movq $0x11, %rcx
adcxq %rbx, %rcx                # rcx = 1, CF = 1
