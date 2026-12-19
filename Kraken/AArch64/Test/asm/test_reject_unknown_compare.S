# Kraken rejects: The outcome depends on an UNKNOWN value

// Comparing an UNKNOWN status reads it, so Kraken predicts nothing: all zeros and all ones would both
// give w5 = 0, and miss w5 = 1.
sub x1, sp, #32
ldxr x2, [x1]
stxr w3, w4, [x1]
cmp w3, #1
cset w5, eq
