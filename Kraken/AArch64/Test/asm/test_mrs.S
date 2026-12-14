# Undefined flags: n, z, c, v

// TPIDR_EL0 is 0 at process start (Linux) and in Kraken's initial state
mrs x1, tpidr_el0
mrs xzr, tpidr_el0
