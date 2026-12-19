// Stores that nothing loads back, so only the memory snapshot sees them.
ldr x1, =0x0123456789abcdef
strb w1, [sp, #-16]
strb w1, [sp, #-14]
