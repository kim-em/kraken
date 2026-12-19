// ldadd at each size and ordering, on seeded memory whose every byte the operation changes. Nothing loads
// the results back, so only the memory snapshot sees them.
ldr x1, =0x0123456789abcdef
ldr x2, =0x1111111111111111
sub x3, sp, #16
str x1, [x3]
ldadd x2, x4, [x3]
sub x3, sp, #32
str x1, [x3]
ldadda w2, w5, [x3]
sub x3, sp, #48
str x1, [x3]
ldaddalb w2, w6, [x3]
sub x3, sp, #64
str x1, [x3]
ldaddlh w2, w7, [x3]
