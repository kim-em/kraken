# Test compare and exchange with a memory destination
# Tests: cmpxchgq/cmpxchgl to memory, success and failure

pushq $0x1234
movq $0x1234, %rax
movq $0x5678, %rbx
cmpxchgq %rbx, (%rsp)            # (%rsp) = 0x5678, ZF = 1
cmpxchgq %rbx, (%rsp)            # rax = 0x5678, (%rsp) unchanged, ZF = 0
movq $0xFFFFFFFF00005678, %rax
movq $0x9ABC, %rcx
cmpxchgl %ecx, (%rsp)            # (%rsp) = 0x9ABC, rax unchanged, ZF = 1
cmpxchgl %ecx, (%rsp)            # rax = 0x9ABC (zero-extended), ZF = 0
popq %rdx                        # rdx = 0x9ABC

# The address uses the accumulator before it receives the destination
movq %rsp, %rax
subq $8, %rax
movq $0, -8(%rsp)
cmpxchgq %rbx, (%rax)            # rax = 0, -8(%rsp) unchanged
