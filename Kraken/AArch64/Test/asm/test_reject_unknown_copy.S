# Kraken rejects: The outcome depends on an UNKNOWN value

// After a store-exclusive to another size, its status is UNKNOWN. Copying it reads it, so Kraken
// predicts nothing: comparing the copy with the status bit by bit would accept them unequal.
sub x1, sp, #32
ldxr x2, [x1]
stxr w3, w4, [x1]
mov w5, w3
