# Test: cmpxchg16b on a %fs: operand compares and writes at the FS base (800 bytes below the
# initial rsp) plus the offset, which is 16-byte aligned.
movq $0x42, %rax
movq %rax, -784(%rsp)
movq $0x0123456789ABCDEF, %rdx
movq %rdx, -776(%rsp)
movq $0x1111, %rbx
movq $0x2222, %rcx
cmpxchg16b %fs:16                # %fs:16 = 0x1111, %fs:24 = 0x2222, ZF = 1
movq -784(%rsp), %rsi            # rsi = 0x1111
movq -776(%rsp), %rdi            # rdi = 0x2222
cmpxchg16b %fs:16                # rax = 0x1111, rdx = 0x2222, ZF = 0
