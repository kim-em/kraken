# Outcomes: any

// `ldxp` with one destination twice (CONSTRAINED UNPREDICTABLE, which GNU as assembles with a warning) is
// UNDEFINED, or a NOP, or loads and leaves the register UNKNOWN, which is then overwritten.
sub x1, sp, #16
ldxp x0, x0, [x1]
mov x0, #7
