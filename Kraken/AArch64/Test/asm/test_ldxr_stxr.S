# Outcomes: any

// Load-exclusive then store-exclusive to the same address and size, at every width, through sp and
// through a register. Each store-exclusive either stores, with status 0, or fails, with status 1; QEMU
// stores.
sub sp, sp, #32
ldxr x2, [sp]
stxr w3, x1, [sp]
add x4, sp, #8
ldxr w5, [x4]
stxr w6, w7, [x4, #0]
ldaxrb w8, [x4]
stlxrb w9, w10, [x4]
ldxrh w11, [sp]
stlxrh w12, w13, [sp]
ldaxr x14, [x4]
stlxr wzr, x15, [x4]
ldr x16, [sp]
ldr x17, [sp, #8]
add sp, sp, #32
