# Test: with a 32-bit address size, the offset wraps at 32 bits before the 64-bit FS base
# (800 bytes below the initial rsp) is added (Intel SDM Vol. 1, 3.3.7).
movq $0x1122334455667788, %rdx
movq %rdx, -792(%rsp)
movl $0xfffffff0, %ebx
movq %fs:0x18(%ebx), %rax        # offset (0xfffffff0 + 0x18) mod 2^32 = 8: rax = 0x1122334455667788
