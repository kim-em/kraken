# Kraken rejects: An instruction that reads the PC is not predicted

// A label's address in an operand, here its low 12 bits after a labelled store-exclusive that leaves one
// state, depends on where the code is.
sub x1, sp, #16
ldxr x2, [x1]
stxr wzr, x2, [x1]
add x0, x0, :lo12:here
here:
