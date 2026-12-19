# Expected fault: undefined

// `udf` is UNDEFINED: QEMU raises SIGILL with `si_code` ILL_ILLOPC (ILL_ILLOPN before QEMU 10.2), at its PC,
// and Kraken an invalid opcode at the same instruction.
mov x0, #1
udf #0
