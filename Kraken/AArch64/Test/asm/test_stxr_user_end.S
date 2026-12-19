# Outcomes: any

// The test's own label `_end`, before a store-exclusive: Kraken runs from the first instruction to the
// end of the program, which its layout gives, not to a label of that name.
sub x1, sp, #16
ldxr x2, [x1]
_end:
stxr w3, x2, [x1]
mov x4, #5
