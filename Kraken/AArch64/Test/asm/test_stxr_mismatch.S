# Outcomes: any

// A store-exclusive to another address or size than its load-exclusive's is CONSTRAINED UNPREDICTABLE
// (B2.12.5): the status is UNKNOWN, and so is the data of each access (another address) or the block of
// the larger size (another size). After another address the monitor is UNKNOWN: Open, or still marked by
// the load-exclusive, so the next store-exclusive is again a mismatch or fails. These are 20.0's rows for
// the Neoverse N2, which stores, with status 0, at +0 and +4. QEMU fails at +4 and +8, storing nothing,
// and at +0 stores and still returns status 1. Each row has its own 16 bytes, and no instruction reads an
// UNKNOWN status or byte.
sub sp, sp, #64
ldxr x1, [sp]
stxr w2, w3, [sp]
add x4, sp, #16
add x5, sp, #20
ldxr x6, [x4]
stxr w7, w8, [x5]
add x9, sp, #32
add x10, sp, #40
ldxr x11, [x9]
stxr w12, x13, [x10]
add x14, sp, #48
stxr w15, w16, [x14]
add sp, sp, #64
