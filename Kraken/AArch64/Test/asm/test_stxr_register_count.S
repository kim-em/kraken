# Outcomes: any

// A store-exclusive of the same address and size as its load-exclusive, but another number of registers,
// is CONSTRAINED UNPREDICTABLE (B2.12.5.1): a Data Abort, or it always fails, with status 1, or always
// passes, with status 0.
sub sp, sp, #16
ldxp w1, w2, [sp]
stxr w3, x4, [sp]
ldxr x5, [sp]
stxp w6, w7, w8, [sp]
add sp, sp, #16
