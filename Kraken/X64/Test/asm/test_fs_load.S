# Test: a %fs: load reads at the FS base plus the offset. The runner's FS base is the lowest
# address of the stack mapping, 800 bytes below the initial rsp.
movq $0x1122334455667788, %rbx
movq %rbx, -792(%rsp)
movq %fs:8, %rax                 # rax = 0x1122334455667788
