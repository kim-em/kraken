// Store-release, then load-acquire, at every width, through sp and through a register
sub sp, sp, #32
stlr x1, [sp]
ldar x2, [sp]
add x3, sp, #8
stlr w4, [x3]
ldar w5, [x3]
ldar x6, [x3]
stlrb w7, [x3]
ldarb w8, [x3]
ldarh w9, [x3, #0]
stlrh w10, [sp, #0]
ldarh w11, [sp]
ldar x12, [sp, #0]
add x13, sp, #16
ldar x14, [x13]
stlr xzr, [x13]
ldar w15, [x13]
ldarb wzr, [x13]
add sp, sp, #32
