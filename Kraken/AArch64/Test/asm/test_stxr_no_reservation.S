// A store-exclusive with no reservation fails, with status 1, and stores nothing: at the start, after
// `clrex`, and after another store-exclusive, which clears the monitor whether or not it stores.
sub sp, sp, #32
stxr w1, x2, [sp]
ldxr x3, [sp]
clrex
stxr w4, x5, [sp]
add x6, sp, #8
stxrb w7, w8, [x6]
stlxp w9, x10, x11, [sp]
stxrh w12, w13, [x6]
add sp, sp, #32
