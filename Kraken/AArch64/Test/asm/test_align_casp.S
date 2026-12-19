# QEMU CPU: cortex-a55
# Expected fault: alignment

// Without FEAT_LSE2 (cortex-a55), a misaligned casp faults, although its bytes are mapped
sub x1, sp, #24
casp x2, x3, x4, x5, [x1]
