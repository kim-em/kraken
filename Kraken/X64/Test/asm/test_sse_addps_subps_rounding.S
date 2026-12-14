# Test: addps and subps round to nearest even in each lane, and overflow to infinity

subq $0x40, %rsp
movl $0x3f800000, 0(%rsp)   # lane 0: 1.0f
movl $0x3f800001, 4(%rsp)   # lane 1: 1.0f + 2^-23
movl $0x3f800000, 8(%rsp)   # lane 2: 1.0f
movl $0x7f7fffff, 12(%rsp)  # lane 3: max finite
movl $0x33800000, 16(%rsp)  # lane 0: 2^-24
movl $0x33800000, 20(%rsp)  # lane 1: 2^-24
movl $0x33c00000, 24(%rsp)  # lane 2: 3 * 2^-25
movl $0x7f7fffff, 28(%rsp)  # lane 3: max finite
movl $0x3f800000, 32(%rsp)  # lane 0: 1.0f
movl $0x3f800000, 36(%rsp)  # lane 1: 1.0f
movl $0xff7fffff, 40(%rsp)  # lane 2: -max finite
movl $0x3f800000, 44(%rsp)  # lane 3: 1.0f
movl $0x33000000, 48(%rsp)  # lane 0: 2^-25
movl $0x33400000, 52(%rsp)  # lane 1: 3 * 2^-26
movl $0x7f7fffff, 56(%rsp)  # lane 2: max finite
movl $0x3f7fffff, 60(%rsp)  # lane 3: 1.0f - 2^-24

movaps 0(%rsp), %xmm0
movaps 16(%rsp), %xmm1
addps %xmm1, %xmm0           # <0x3f800000 (tie to even), 0x3f800002 (tie to even), 0x3f800001, +inf>
movaps 0(%rsp), %xmm2
addps 16(%rsp), %xmm2        # the same from memory

movaps 32(%rsp), %xmm3
movaps 48(%rsp), %xmm4
subps %xmm4, %xmm3           # <0x3f800000 (tie to even), 0x3f7fffff, -inf, 0x33800000 (exact)>
movaps 32(%rsp), %xmm5
subps 48(%rsp), %xmm5        # the same from memory

addq $0x40, %rsp
