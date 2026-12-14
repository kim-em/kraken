# Test: addps and subps take and give subnormals in each lane (no DAZ or FTZ)

subq $0x40, %rsp
movl $0x00000001, 0(%rsp)   # lane 0: 2^-149
movl $0x007fffff, 4(%rsp)   # lane 1: largest subnormal
movl $0x00800000, 8(%rsp)   # lane 2: 2^-126
movl $0x80000001, 12(%rsp)  # lane 3: -2^-149
movl $0x00000002, 16(%rsp)  # lane 0: 2^-148
movl $0x00000001, 20(%rsp)  # lane 1: 2^-149
movl $0x80000001, 24(%rsp)  # lane 2: -2^-149
movl $0x80000002, 28(%rsp)  # lane 3: -2^-148
movl $0x00000001, 32(%rsp)  # lane 0: 2^-149
movl $0x80000005, 36(%rsp)  # lane 1: -5 * 2^-149
movl $0x00800001, 40(%rsp)  # lane 2: 2^-126 + 2^-149
movl $0x3f800000, 44(%rsp)  # lane 3: 1.0f
movl $0x00000001, 48(%rsp)  # lane 0: 2^-149
movl $0x00000003, 52(%rsp)  # lane 1: 3 * 2^-149
movl $0x00800000, 56(%rsp)  # lane 2: 2^-126
movl $0x00000001, 60(%rsp)  # lane 3: 2^-149

movaps 0(%rsp), %xmm0
movaps 16(%rsp), %xmm1
addps %xmm1, %xmm0           # <0x00000003, 0x00800000, 0x007fffff, 0x80000003>
movaps 0(%rsp), %xmm2
addps 16(%rsp), %xmm2        # the same from memory

movaps 32(%rsp), %xmm3
movaps 48(%rsp), %xmm4
subps %xmm4, %xmm3           # <+0, 0x80000008, 0x00000001, 0x3f800000 (inexact)>
movaps 32(%rsp), %xmm5
subps 48(%rsp), %xmm5        # the same from memory

addq $0x40, %rsp
