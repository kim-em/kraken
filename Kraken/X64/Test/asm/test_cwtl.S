# Test: cwtl sign-extends %ax into %eax, clearing bits 32-63 of %rax.
movabsq $0x1122334455668001, %rax
cwtl                    # rax = 0x00000000ffff8001
