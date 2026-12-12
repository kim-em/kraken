# Test compare and exchange with 16-bit and 8-bit registers, which keep the upper bits
# Tests: cmpxchgw, cmpxchgb success and failure

movq $0x1111111111110042, %rax
movq $0x2222222222220042, %rbx
movq $0x3333333333330077, %rcx
cmpxchgb %cl, %bl                # bl = 0x77, ZF = 1
cmpxchgb %cl, %bl                # al = 0x77, ZF = 0, OF = 0 (0x42 - 0x77)
movq $0x4444444444448000, %rdx
cmpxchgw %cx, %dx                # ax = 0x8000, ZF = 0, OF = 1 (0x0077 - 0x8000)
