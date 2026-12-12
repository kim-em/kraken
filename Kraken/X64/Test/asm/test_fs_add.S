# Test: a %fs: source operand of an arithmetic instruction. As in the System V ABI's TLS layout,
# %fs:0 holds the FS base (800 bytes below the initial rsp).
movq $0x10, %rax
addq %fs:0, %rax                 # rax = FS base + 0x10
