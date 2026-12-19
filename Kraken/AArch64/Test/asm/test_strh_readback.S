// Stores that nothing loads back, so only the memory snapshot sees them.
ldr x1, =0x0123456789abcdef
strh w1, [sp, #-16]
strh w1, [sp, #-12]
