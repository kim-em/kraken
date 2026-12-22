# Test: mulxq with the same register for both halves keeps the high half

movq $-1, %rdx
movq $3, %rbx
mulxq %rbx, %rcx, %rcx          # rdx * rbx = 2 * 2^64 + 0xFFFFFFFFFFFFFFFD: rcx = 2
