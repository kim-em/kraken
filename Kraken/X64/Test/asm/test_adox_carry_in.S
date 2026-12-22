# Test: adoxq adds OF, sets OF to the unsigned carry out, and keeps CF, SF, ZF, AF and PF

movq $0x7FFFFFFFFFFFFFFF, %rax
addq $1, %rax                   # CF = 0, OF = SF = AF = PF = 1, ZF = 0

movq $-16, %rbx
movq $0x10, %rcx
adoxq %rbx, %rcx                # rcx = 1, OF = 1 (unsigned carry, no signed overflow)
