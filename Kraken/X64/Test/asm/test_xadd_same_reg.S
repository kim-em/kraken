# Test exchange and add with the same register as both operands
# Tests: the destination is written last, so the register holds the sum

movq $0x4000000000000001, %rax
xaddq %rax, %rax                 # rax = 0x8000000000000002, OF = 1
movq $0xFFFFFFFF80000000, %rbx
xaddl %ebx, %ebx                 # rbx = 0, CF = ZF = OF = 1
