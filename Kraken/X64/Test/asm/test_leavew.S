# Test: leavew moves %rbp into %rsp, then pops only %bp, keeping the upper bits of %rbp.
movabsq $0x1122334455667788, %rax
pushq %rax
movq %rsp, %rbp
subq $64, %rsp
leavew                  # rsp = rbp + 2, low 16 bits of rbp = 0x7788
