# QEMU CPU: cortex-a35, cortex-a53, cortex-a57, cortex-a72, a64fx, cortex-a55, cortex-a76, neoverse-n1
# Outcomes: any

// After an 8-byte reservation, a misaligned 4-byte store-exclusive inside it either faults or fails.
// With FEAT_LSE2 the access is permitted, and the Neoverse N2 of 20.0's hosted run stores it, with status
// 0: that is outside Kraken's model, which has no FEAT_LSE2.
sub x1, sp, #16
ldxr x2, [x1]
add x3, x1, #2
stxr w4, w5, [x3]
