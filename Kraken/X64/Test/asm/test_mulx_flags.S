# Test: mulxq with a zero high half leaves CF and OF set, and all other flags unchanged

movq $0x8000000000000000, %rax
addq %rax, %rax                 # CF = OF = ZF = PF = 1, SF = AF = 0

movq $100, %rdx
movq $3, %rbx
mulxq %rbx, %r8, %r9            # r9 = 0, r8 = 300
