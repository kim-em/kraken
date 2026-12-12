# Test: with a %fs: override, base + index * scale + displacement is the offset from the FS base
# (800 bytes below the initial rsp).
movq $0x1122334455667788, %rdx
movq %rdx, -760(%rsp)
movq $8, %rbx
movq $4, %rcx
movq %fs:16(%rbx,%rcx,4), %rax   # offset 16 + 8 + 4 * 4 = 40: rax = 0x1122334455667788
