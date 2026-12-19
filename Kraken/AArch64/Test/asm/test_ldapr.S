// Load-acquire RCpc at every width, through sp and through a register
sub sp, sp, #32
stp x1, x2, [sp]
ldapr x3, [sp]
ldapr w4, [sp, #0]
add x5, sp, #8
ldapr x6, [x5]
ldaprb w7, [x5]
ldaprh w8, [x5, #0]
ldaprh w9, [sp]
ldaprb wzr, [sp]
add x10, sp, #16
ldapr x11, [x10]
add sp, sp, #32
