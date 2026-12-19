# Outcomes: any

// A load-exclusive with an `sp` base is not TagChecked by its encoding, and a store-exclusive with another
// base at the same address is: a pair with different TagChecked properties may return an UNKNOWN status
// and leave the data UNKNOWN (B2.12.5), so neither is used, though both may be overwritten.
sub sp, sp, #16
ldxr x2, [sp]
mov x1, sp
stxr w3, x4, [x1]
mov w3, #7
str x5, [sp]
add sp, sp, #16
