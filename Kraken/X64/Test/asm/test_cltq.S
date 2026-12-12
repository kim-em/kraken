# Test: cltq sign-extends %eax into %rax.
movabsq $0x1122334480000001, %rax
cltq                    # rax = 0xffffffff80000001
