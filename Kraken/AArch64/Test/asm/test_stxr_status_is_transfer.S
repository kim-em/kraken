# Outcomes: any

// A store-exclusive whose status register is also its transfer register (CONSTRAINED UNPREDICTABLE, which
// GNU as assembles with a warning) is UNDEFINED, or a NOP, or stores an UNKNOWN value.
sub x1, sp, #16
ldxr x2, [x1]
stxr w2, x2, [x1]
