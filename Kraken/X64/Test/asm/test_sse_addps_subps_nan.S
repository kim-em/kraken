# Test: addps and subps propagate a NaN operand in each lane, quieted, the destination's winning
# when both are NaN; an invalid operation (inf - inf) gives the default NaN 0xffc00000

subq $0x40, %rsp
movl $0x7f800001, 0(%rsp)   # lane 0: SNaN
movl $0x7fc00005, 4(%rsp)   # lane 1: QNaN
movl $0x3f800000, 8(%rsp)   # lane 2: 1.0f
movl $0x7f800000, 12(%rsp)  # lane 3: +inf
movl $0xffc00007, 16(%rsp)  # lane 0: QNaN
movl $0xff800003, 20(%rsp)  # lane 1: SNaN
movl $0x7fa00000, 24(%rsp)  # lane 2: SNaN
movl $0xff800000, 28(%rsp)  # lane 3: -inf
movl $0xff800001, 32(%rsp)  # lane 0: SNaN
movl $0x40000000, 36(%rsp)  # lane 1: 2.0f
movl $0xff800000, 40(%rsp)  # lane 2: -inf
movl $0x7f800000, 44(%rsp)  # lane 3: +inf
movl $0x7f800002, 48(%rsp)  # lane 0: SNaN
movl $0xffc00009, 52(%rsp)  # lane 1: QNaN
movl $0xff800000, 56(%rsp)  # lane 2: -inf
movl $0x7f800000, 60(%rsp)  # lane 3: +inf

movaps 0(%rsp), %xmm0
movaps 16(%rsp), %xmm1
addps %xmm1, %xmm0           # <0x7fc00001, 0x7fc00005, 0x7fe00000, 0xffc00000>
movaps 0(%rsp), %xmm2
addps 16(%rsp), %xmm2        # the same from memory

movaps 32(%rsp), %xmm3
movaps 48(%rsp), %xmm4
subps %xmm4, %xmm3           # <0xffc00001, 0xffc00009, 0xffc00000, 0xffc00000>
movaps 32(%rsp), %xmm5
subps 48(%rsp), %xmm5        # the same from memory

addq $0x40, %rsp
