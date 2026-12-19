# Kraken rejects: The outcome depends on an UNKNOWN value

// A store-exclusive whose status register is also its base (CONSTRAINED UNPREDICTABLE, which GNU as
// assembles with a warning) stores at an UNKNOWN address, unless it is UNDEFINED or a NOP: whether it
// matches the reservation depends on that address.
sub x1, sp, #16
ldxr x2, [x1]
stxr w1, x2, [x1]
