# QEMU CPU: cortex-a76
# Expected fault: alignment

// Without FEAT_LSE2 (cortex-a76), a misaligned ldadd faults, although its bytes are mapped
sub x1, sp, #12
ldadd x0, x2, [x1]
