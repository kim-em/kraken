# Kraken rejects: Exclusive access outside memory is not modelled

// A store-exclusive whose status register is also its base (CONSTRAINED UNPREDICTABLE, which GNU as
// assembles with a warning) stores at an UNKNOWN address, unless it is UNDEFINED or a NOP. The runner
// resolves the address to all zeros and to all ones, both outside memory, where Kraken does not model an
// exclusive, so the whole run is an error.
sub x1, sp, #16
ldxr x2, [x1]
stxr w1, x2, [x1]
