# Outcomes: any

// A store-exclusive whose status register is also a transfer register (CONSTRAINED UNPREDICTABLE) is
// UNDEFINED, or a NOP, or stores an UNKNOWN value. GNU as assembles these with a warning and Clang rejects
// them, so QEMU runs their encodings.
sub x1, sp, #16
ldxr x2, [x1]
stxr w2, x2, [x1]          // .inst 0xc8027c22
sub x1, sp, #48
ldxp x2, x3, [x1]
stxp w2, x2, x3, [x1]      // .inst 0xc8220c22
