# Resolved: tprel tv = 4672

// Local-exec TLS: x0 = TPIDR_EL0 + TPREL(tv). In the static test binary the TLS block follows the
// 16-byte TCB at the thread pointer, and tv is 0x1230 bytes into it, so TPREL(tv) = 0x1240.
mrs x1, tpidr_el0
add x0, x1, :tprel_hi12:tv, lsl #12
add x0, x0, :tprel_lo12_nc:tv

.pushsection .tbss, "awT", @nobits
.zero 0x1230
tv:
.zero 8
.popsection
