// Store-release at each size, of a seeded value that differs from the 0xff fill. Nothing loads the
// stores back, so only the memory snapshot sees them.
ldr x1, =0x0123456789abcdef
sub x2, sp, #16
stlr x1, [x2]
sub x2, sp, #32
stlr w1, [x2]
sub x2, sp, #48
stlrb w1, [x2]
sub x2, sp, #64
stlrh w1, [x2]
