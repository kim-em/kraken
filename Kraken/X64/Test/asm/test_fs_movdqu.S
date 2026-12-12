# Test: a %fs: memory operand of an SSE instruction (FS base 800 bytes below the initial rsp).
movq $0x1122334455667788, %rbx
movq %rbx, -768(%rsp)
movdqu %fs:32, %xmm0             # xmm0 = 0xffffffffffffffff1122334455667788
