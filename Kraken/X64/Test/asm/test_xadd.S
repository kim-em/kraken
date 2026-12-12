# Test exchange and add instruction
# Tests: xaddq, xaddl register-register (flags, zero extension)

# ----- 64-bit xaddq register-register: carry and zero -----
movq $0xFFFFFFFFFFFFFFFF, %rax
movq $1, %rbx
xaddq %rax, %rbx                 # rax = 1, rbx = 0, CF = ZF = 1

# ----- 32-bit xaddl zero-extends both registers; signed overflow -----
movq $0xFFFFFFFF7FFFFFFF, %rcx
movq $0xFFFFFFFF00000001, %rdx
xaddl %ecx, %edx                 # rcx = 1, rdx = 0x80000000, OF = SF = 1
