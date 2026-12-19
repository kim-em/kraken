# Kraken rejects: Access outside the stack mapping

// A store-exclusive that fails still requires the write permission of its store, and Kraken maps only the
// stack, so this one, at address 0, is an error (QEMU raises SIGSEGV).
clrex
mov x1, #0
stxr w2, x3, [x1]
