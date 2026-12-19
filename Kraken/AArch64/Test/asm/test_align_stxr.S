# QEMU CPU: cortex-a35, cortex-a53, cortex-a57, cortex-a72, a64fx, cortex-a55, cortex-a76, neoverse-n1
# Outcomes: any

// A misaligned store-exclusive with no reservation either faults or fails, with status 1 and nothing
// stored: the order of the alignment and monitor checks is IMPLEMENTATION DEFINED. QEMU fails it; the
// Neoverse N2 of 20.0's hosted run faults when the access crosses 16 bytes, as this one does.
sub x1, sp, #20
stxr w2, x3, [x1]
