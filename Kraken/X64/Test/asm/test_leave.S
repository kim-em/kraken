# Test: leave moves %rbp into %rsp, then pops %rbp.
movabsq $0x1122334455667788, %rax
pushq %rax              # the caller's frame pointer
movq %rsp, %rbp
subq $64, %rsp          # locals
leave                   # rsp back to its initial value, rbp = 0x1122334455667788
