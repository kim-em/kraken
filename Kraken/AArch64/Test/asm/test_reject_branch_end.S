# Kraken rejects: A reference to a label that the program does not define is not predicted

// A branch to `_end`, which the runner adds after the program, but which the binary's linker defines
// at the end of its data.
sub x1, sp, #16
ldxr x2, [x1]
stxr wzr, x2, [x1]
b _end
