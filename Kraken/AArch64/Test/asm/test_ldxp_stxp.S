# Outcomes: any

// Load-exclusive pair then store-exclusive pair to the same address, at both widths. The first register
// is at the lower address.
sub sp, sp, #32
stp x1, x2, [sp]
ldxp x3, x4, [sp]
stxp w5, x6, x7, [sp]
add x8, sp, #16
ldaxp w9, w10, [x8]
stlxp w11, w12, w13, [x8]
ldaxp xzr, x14, [sp]
stlxp w15, x16, x17, [sp]
ldp x18, x19, [sp]
add sp, sp, #32
