# Kraken rejects: Access outside the stack mapping

// A store-exclusive that fails may require the write permission of its store, and Kraken maps only the
// stack, so this one, at address 0, makes the whole run an error. (QEMU makes no access: it returns
// status 1 without a fault, an outcome Arm also permits.)
clrex
mov x1, #0
stxr w2, x3, [x1]
