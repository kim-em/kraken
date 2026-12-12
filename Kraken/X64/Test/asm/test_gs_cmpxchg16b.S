# Test: lock cmpxchg16b on a %gs: operand compares and writes at the GS base (400 bytes below the
# initial rsp) plus the offset, which is 16-byte aligned.
movq $0x42, %rax
movq %rax, -384(%rsp)
movq $0x0123456789ABCDEF, %rdx
movq %rdx, -376(%rsp)
movq $0x1111, %rbx
movq $0x2222, %rcx
lock cmpxchg16b %gs:16           # %gs:16 = 0x1111, %gs:24 = 0x2222, ZF = 1
movq -384(%rsp), %rsi            # rsi = 0x1111
movq -376(%rsp), %rdi            # rdi = 0x2222
