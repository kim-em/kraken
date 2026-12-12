# Test compare and exchange with register operands
# Tests: cmpxchgq success and failure, flags as for cmp of the accumulator with the destination

# ----- Equal: the destination gets the source, the accumulator is kept -----
movq $5, %rax
movq $5, %rbx
movq $9, %rcx
cmpxchgq %rcx, %rbx              # rbx = 9, rax = 5, ZF = 1

# ----- Not equal: the accumulator gets the destination -----
movq $3, %rax
movq $7, %rdx
movq $11, %rsi
cmpxchgq %rsi, %rdx              # rax = 7, rdx = 7, ZF = 0, CF = SF = 1 (3 - 7)
