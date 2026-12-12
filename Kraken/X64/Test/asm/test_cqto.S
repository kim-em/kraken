# Test: cqto copies the sign of a negative %rax into all of %rdx.
movabsq $0x8000000000000001, %rax
movabsq $0x1122334455667788, %rdx
cqto                    # rdx = 0xffffffffffffffff
