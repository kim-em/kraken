# Test: mfence leaves registers, flags and memory alone.
movq $1, %rax
movq %rax, -8(%rsp)
subq $2, %rax           # rax = -1, CF = SF = 1
mfence
movq -8(%rsp), %rbx     # rbx = 1
