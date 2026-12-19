# QEMU CPU: cortex-a76
# Expected fault: alignment

// Without FEAT_LSE2 (cortex-a76), a misaligned cash faults, although its bytes are mapped
sub x1, sp, #15
cash w0, w2, [x1]
