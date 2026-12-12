# Test compare and exchange with 32-bit registers
# Tests: on success the destination is zero-extended and the accumulator kept; on failure
# the accumulator is zero-extended and the destination register is not written

# ----- Equal -----
movq $0xAAAAAAAA00000005, %rax
movq $0xBBBBBBBB00000005, %rbx
movq $0xCCCCCCCC00000009, %rcx
cmpxchgl %ecx, %ebx              # rbx = 9, rax = 0xAAAAAAAA00000005, ZF = 1

# ----- Not equal -----
movq $0xAAAAAAAA00000003, %rax
movq $0xBBBBBBBB00000007, %rdx
movq $0xCCCCCCCC0000000B, %rsi
cmpxchgl %esi, %edx              # rax = 7, rdx = 0xBBBBBBBB00000007, ZF = 0
