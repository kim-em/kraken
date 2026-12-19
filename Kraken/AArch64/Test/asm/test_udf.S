# Expected fault: undefined

// `udf` is UNDEFINED: QEMU raises SIGILL with `si_code` ILL_ILLOPC, and Kraken an invalid opcode.
mov x0, #1
udf #0
