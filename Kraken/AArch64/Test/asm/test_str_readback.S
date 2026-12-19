// Stores that nothing loads back, so only the memory snapshot sees them.
ldr x1, =0x0123456789abcdef
str x1, [sp, #-16]
str w1, [sp, #-24]
