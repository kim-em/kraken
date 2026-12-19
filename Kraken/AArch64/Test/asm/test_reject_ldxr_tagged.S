# Kraken rejects: Exclusive access through a tagged pointer (top-byte-ignore) is not modelled

// A load-exclusive through a pointer to the stack with a nonzero top byte. Linux ignores the top byte
// of a data address, so the hardware loads from the stack, but Kraken models no top-byte-ignore.
movz x3, #0xab00, lsl #48
sub x1, sp, #16
orr x1, x1, x3
ldxr x2, [x1]
stxr w4, x2, [x1]
