# Test: adoxq sets OF on an unsigned carry out and keeps CF, SF, ZF, AF and PF

movq $-1, %rax
addq $1, %rax                   # CF = ZF = AF = PF = 1, OF = SF = 0

movq $-16, %rbx
movq $0x11, %rcx
adoxq %rbx, %rcx                # rcx = 1, OF = 1 (unsigned carry, no signed overflow)
