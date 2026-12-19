// Stores that nothing loads back, so only the memory snapshot sees them.
ldr x1, =0x0123456789abcdef
ldr x2, =0xfedcba9876543210
stp x1, x2, [sp, #-32]
stp w2, w1, [sp, #-48]
