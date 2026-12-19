# Resolved: tprel tv = 4672

// Local-exec TLS with addends: x0 = TPIDR_EL0 + TPREL(tv + 0xdc0) and x2 = TPIDR_EL0 + TPREL(tv - 0x241).
// TPREL(tv) = 0x1240 (see test_tls_local_exec.S), so the addends take the offset to 0x2000 and 0xfff,
// across a 4 KiB boundary each way: the addend applies to TPREL(tv) before either half is taken.
mrs x1, tpidr_el0
add x0, x1, :tprel_hi12:tv+0xdc0, lsl #12
add x0, x0, :tprel_lo12_nc:tv+0xdc0
add x2, x1, :tprel_hi12:tv-0x241, lsl #12
add x2, x2, :tprel_lo12_nc:tv-0x241

.pushsection .tbss, "awT", @nobits
.zero 0x1230
tv:
.zero 8
.popsection
