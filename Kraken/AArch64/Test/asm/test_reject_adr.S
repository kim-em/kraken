# Kraken rejects: An instruction that reads the PC is not predicted

// After a store-exclusive that may store, `adr` reads the PC, which Kraken's layout does not share with
// the binary's.
sub x1, sp, #16
ldxr x2, [x1]
stxr w3, x2, [x1]
adr x0, #4
