# A plain comment line in the preamble leaves the headers after it in force.
# QEMU CPU: cortex-a76
# Expected fault: alignment

// Without FEAT_LSE2 (cortex-a76), a misaligned ldaprh faults, although its bytes are mapped
sub x1, sp, #15
ldaprh w0, [x1]
