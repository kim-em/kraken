# QEMU CPU: cortex-a55
# Expected fault: alignment

// Without FEAT_LSE2 (cortex-a55), a misaligned cash faults, although its bytes are mapped
sub x1, sp, #15
cash w0, w2, [x1]
