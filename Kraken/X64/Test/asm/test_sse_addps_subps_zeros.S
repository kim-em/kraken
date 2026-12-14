# Test: addps and subps give signed zeros in each lane: -0 only for -0 + -0 and -0 - +0,
# and +0 for an exact zero sum of nonzero operands

subq $0x40, %rsp
movl $0x00000000, 0(%rsp)   # lane 0: +0
movl $0x80000000, 4(%rsp)   # lane 1: -0
movl $0x80000000, 8(%rsp)   # lane 2: -0
movl $0x3f800000, 12(%rsp)  # lane 3: 1.0f
movl $0x00000000, 16(%rsp)  # lane 0: +0
movl $0x80000000, 20(%rsp)  # lane 1: -0
movl $0x00000000, 24(%rsp)  # lane 2: +0
movl $0xbf800000, 28(%rsp)  # lane 3: -1.0f
movl $0x80000000, 32(%rsp)  # lane 0: -0
movl $0x80000000, 36(%rsp)  # lane 1: -0
movl $0x00000000, 40(%rsp)  # lane 2: +0
movl $0xbf800000, 44(%rsp)  # lane 3: -1.0f
movl $0x00000000, 48(%rsp)  # lane 0: +0
movl $0x80000000, 52(%rsp)  # lane 1: -0
movl $0x80000000, 56(%rsp)  # lane 2: -0
movl $0xbf800000, 60(%rsp)  # lane 3: -1.0f

movaps 0(%rsp), %xmm0
movaps 16(%rsp), %xmm1
addps %xmm1, %xmm0           # <+0, -0, +0, +0>
movaps 0(%rsp), %xmm2
addps 16(%rsp), %xmm2        # the same from memory

movaps 32(%rsp), %xmm3
movaps 48(%rsp), %xmm4
subps %xmm4, %xmm3           # <-0, +0, +0, +0>
movaps 32(%rsp), %xmm5
subps 48(%rsp), %xmm5        # the same from memory

addq $0x40, %rsp
