# Test: cqto clears %rdx when %rax is non-negative.
movabsq $0x7fffffffffffffff, %rax
movabsq $0x1122334455667788, %rdx
cqto                    # rdx = 0
