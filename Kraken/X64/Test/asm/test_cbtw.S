# Test: cbtw sign-extends %al into %ax, keeping bits 16-63 of %rax.
movabsq $0x1122334455667780, %rax
cbtw                    # rax = 0x112233445566ff80
