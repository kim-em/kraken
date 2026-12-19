# Kraken rejects: The outcome depends on an UNKNOWN value

// After a store-exclusive to another size, the data of the reservation is UNKNOWN. Loading it reads it.
sub x1, sp, #32
ldxr x2, [x1]
stxr w3, w4, [x1]
ldr x6, [x1]
