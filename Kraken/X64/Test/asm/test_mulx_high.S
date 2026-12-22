# Test: mulxq with a nonzero high half, rdx as the source, and flags unchanged

movq $0x7FFFFFFFFFFFFFFF, %rax
addq $1, %rax                   # CF = 0, OF = SF = AF = PF = 1, ZF = 0

movq $-1, %rdx
mulxq %rdx, %r8, %r9            # r9:r8 = rdx * rdx: r9 = 0xFFFFFFFFFFFFFFFE, r8 = 1
