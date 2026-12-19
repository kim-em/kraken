# Kraken rejects: Exclusive access outside memory is not modelled

// Kraken does not model an exclusive outside memory (B2.12.2), so this store-exclusive, at address 0,
// makes the whole run an error. (QEMU makes no access: it returns status 1 without a fault.)
clrex
mov x1, #0
stxr w2, x3, [x1]
