# Outcomes: any

// After a store-exclusive to another size, the data of the reservation is UNKNOWN until a store writes it:
// then a load reads the stored value.
sub x1, sp, #32
ldxr x2, [x1]
stxr w3, w4, [x1]
str x5, [x1]
ldr x6, [x1]
add x7, x6, #1
