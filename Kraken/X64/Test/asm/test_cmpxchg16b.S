# Test compare and exchange of 16 bytes
# Tests: cmpxchg16b success and failure on a 16-byte-aligned operand; only ZF changes

movq $0x0123456789ABCDEF, %r8
pushq %r8                        # high quadword
pushq $0x42                      # low quadword, (%rsp) is 16-byte aligned
movq $0x42, %rax
movq %r8, %rdx
movq $0x1111, %rbx
movq $0x2222, %rcx
movq $0, %r9
cmpq $1, %r9                     # CF = SF = 1, which cmpxchg16b keeps
cmpxchg16b (%rsp)                # (%rsp) = 0x1111, 8(%rsp) = 0x2222, ZF = 1
cmpxchg16b (%rsp)                # rax = 0x1111, rdx = 0x2222, ZF = 0
popq %rsi                        # rsi = 0x1111
popq %rdi                        # rdi = 0x2222
