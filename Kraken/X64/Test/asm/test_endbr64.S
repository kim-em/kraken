# Test: endbr64 leaves registers and flags alone.
movq $1, %rax
subq $2, %rax           # rax = -1, CF = SF = 1
endbr64
