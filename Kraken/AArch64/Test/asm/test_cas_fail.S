// Compare and swap and compare and swap pair whose comparison fails: Rs (and R(s+1)) receive the old
// value, and memory keeps it, whether or not the old value is written back.
ldr x1, =0x0123456789abcdef
ldr x2, =0xfedcba9876543210
sub x3, sp, #16
str x1, [x3]
mov x4, x2
casa x4, x2, [x3]
sub x3, sp, #32
str x1, [x3]
mov w5, w2
casl w5, w2, [x3]
sub x3, sp, #48
str x1, [x3]
mov w6, w2
casalb w6, w2, [x3]
sub x3, sp, #64
str x1, [x3]
mov w7, w2
cash w7, w2, [x3]
// Only the second register of the pair differs.
sub x3, sp, #80
stp x1, x2, [x3]
mov x10, x1
mov x11, x1
mov x8, x2
mov x9, x2
casp x10, x11, x8, x9, [x3]
sub x3, sp, #96
stp w1, w2, [x3]
mov w12, w1
mov w13, w1
caspa w12, w13, w8, w9, [x3]
// Only the first register of the pair differs.
sub x3, sp, #112
stp x1, x2, [x3]
mov x14, x2
mov x15, x2
caspl x14, x15, x8, x9, [x3]
sub x3, sp, #128
stp w1, w2, [x3]
mov w16, w2
mov w17, w2
caspal w16, w17, w8, w9, [x3]
