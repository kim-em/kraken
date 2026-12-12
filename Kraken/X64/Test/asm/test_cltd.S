# Test: cltd copies the sign of %eax into %edx, clearing bits 32-63 of %rdx.
movabsq $0x1122334480000000, %rax
movabsq $0x99aabbccddeeff00, %rdx
cltd                    # rdx = 0x00000000ffffffff
