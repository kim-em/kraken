# QEMU CPU: cortex-a76
# Expected fault: alignment

// Without FEAT_LSE2 (cortex-a76), a misaligned load-exclusive faults, although its bytes are mapped
sub x1, sp, #12
ldxr x0, [x1]
