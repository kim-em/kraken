# Outcomes: any

// A store-exclusive to another address or size than its load-exclusive's is CONSTRAINED UNPREDICTABLE
// (B2.12.5): the status is UNKNOWN, and so is the data at both addresses (another address) or the block
// of the larger size (another size). After another address the monitor is UNKNOWN, so the next
// store-exclusive stores, with status 0, or fails. These are 20.0's rows for the Neoverse N2, which
// stores, with status 0, at +0 and +4. QEMU fails at +4 and +8, storing nothing, and at +0 stores and
// still returns status 1.
sub sp, sp, #32
ldxr x1, [sp]
stxr w2, w3, [sp]
add x4, sp, #4
ldxr x5, [sp]
stxr w6, w7, [x4]
add x8, sp, #8
ldxr x9, [sp]
stxr w10, x11, [x8]
stxr w12, x13, [sp, #0]
add sp, sp, #32
