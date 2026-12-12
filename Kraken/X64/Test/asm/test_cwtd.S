# Test: cwtd copies the sign of %ax into %dx, keeping bits 16-63 of %rdx and all of %rax.
movabsq $0x1122334455668000, %rax
movabsq $0x99aabbccddee0011, %rdx
cwtd                    # rdx = 0x99aabbccddeeffff
