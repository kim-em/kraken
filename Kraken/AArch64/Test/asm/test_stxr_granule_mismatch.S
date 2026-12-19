# Outcomes: any

// After an 8-byte reservation, an aligned 4-byte store-exclusive at the other half of the reservation
// (another address and size in its granule) is CONSTRAINED UNPREDICTABLE: it stores, with status 0, or
// fails, with status 1. QEMU fails it; the Neoverse N2 of 20.0's hosted run stores it. So does an
// 8-byte one at the next doubleword.
sub sp, sp, #16
add x1, sp, #4
ldxr x2, [sp]
stxr w3, w4, [x1]
add x5, sp, #8
ldxr x6, [sp]
stxr w7, x8, [x5]
add sp, sp, #16
