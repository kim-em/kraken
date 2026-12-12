# Test: a %gs: load reads at the GS base plus the offset. The runner's GS base is the middle of
# the stack mapping, 400 bytes below the initial rsp.
movq $0x1122334455667788, %rbx
movq %rbx, -392(%rsp)
movq %gs:8, %rax                 # rax = 0x1122334455667788
