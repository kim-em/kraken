# Test: adcxq adds CF, clears CF without a carry out, and keeps OF, SF, ZF, AF and PF

movq $-1, %rax
addq $1, %rax                   # CF = ZF = AF = PF = 1, OF = SF = 0

movq $0x10, %rbx
movq $0x7FFFFFFFFFFFFFF0, %rcx
adcxq %rbx, %rcx                # rcx = 0x8000000000000001, CF = 0
