# Undefined flags: of, sf, af, pf

# Test: a memory bit string addressed with %fs: (FS base 800 bytes below the initial rsp).
movq $0, %rbx
movq %rbx, -784(%rsp)
movq $67, %rax                   # word 1 (byte +8), bit 3
btcq %rax, %fs:8                 # toggles bit 3 of the qword at %fs:16, CF = 0
movq -784(%rsp), %rcx            # rcx = 8
