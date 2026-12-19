# QEMU CPU: cortex-a76
# Expected fault: alignment

// Without FEAT_LSE2 (cortex-a76), a misaligned casp faults, although its bytes are mapped
sub x1, sp, #24
casp x2, x3, x4, x5, [x1]
