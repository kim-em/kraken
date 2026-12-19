// `clrex` clears the reservation, so the store-exclusive that follows fails, with status 1. Its
// immediate (`CRm`) is ignored.
sub sp, sp, #16
ldxr x1, [sp]
clrex
stxr w2, x3, [sp]
ldaxrh w4, [sp]
clrex
stlxrh w5, w6, [sp]
ldxr w7, [sp]
clrex #3
stxr w8, w9, [sp]
add sp, sp, #16
