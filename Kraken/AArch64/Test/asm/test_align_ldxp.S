# QEMU CPU: cortex-a76
# Expected fault: alignment

// A load-exclusive pair must be aligned to its whole access: 8 bytes for a pair of words
sub x1, sp, #12
ldxp w2, w3, [x1]
