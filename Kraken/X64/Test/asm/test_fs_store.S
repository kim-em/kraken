# Test: a %fs: store writes at the FS base (800 bytes below the initial rsp) plus the offset.
movq $0x1122334455667788, %rbx
movq %rbx, %fs:16
movq -784(%rsp), %rax            # rax = 0x1122334455667788
