# QEMU CPU: cortex-a76
# Expected fault: alignment

// Without FEAT_LSE2 (cortex-a76), a misaligned stlrh faults, although its bytes are mapped
sub x1, sp, #15
stlrh w2, [x1]
