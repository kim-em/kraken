# QEMU CPU: cortex-a35, cortex-a53, cortex-a57, cortex-a72, a64fx, cortex-a55, cortex-a76, neoverse-n1
# Outcomes: any

// A misaligned store-exclusive pair, after a reservation of another address, either faults or fails
sub x1, sp, #32
ldxp x2, x3, [x1]
add x4, x1, #8
stxp w5, x6, x7, [x4]
