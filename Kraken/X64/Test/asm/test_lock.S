# Test the lock prefix, which makes no difference to a single thread
# Tests: lock with add, inc, xadd, cmpxchg, xchg and cmpxchg16b on memory

pushq $0
pushq $5                         # (%rsp) is 16-byte aligned
lock addq $3, (%rsp)             # (%rsp) = 8
lock incq (%rsp)                 # (%rsp) = 9
movq $1, %rax
lock xaddq %rax, (%rsp)          # rax = 9, (%rsp) = 10
movq $10, %rax
movq $20, %rbx
lock cmpxchgq %rbx, (%rsp)       # (%rsp) = 20, ZF = 1
movq $30, %rcx
lock xchgq %rcx, (%rsp)          # rcx = 20, (%rsp) = 30
movq $30, %rax
movq $0, %rdx
movq $40, %rbx
movq $50, %rcx
lock cmpxchg16b (%rsp)           # (%rsp) = 40, 8(%rsp) = 50, ZF = 1
popq %rsi                        # rsi = 40
popq %rdi                        # rdi = 50
