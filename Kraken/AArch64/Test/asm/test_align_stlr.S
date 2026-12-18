# QEMU CPU: cortex-a76
# Expected fault: alignment

// Without FEAT_LSE2 (cortex-a76), a misaligned stlr faults, although its bytes are mapped
sub x1, sp, #15
stlr x2, [x1]
