# Outcomes: any

// A store-exclusive wider than its load-exclusive's reservation may fail before the monitor is cleared
// (AArch64_IsExclusiveVA may return FALSE, Arm ARM J1.2.3.37-38): status 1, nothing stored, and the
// reservation kept, so the following store-exclusive of the reserved size may still pass. Otherwise the
// wider one is a size mismatch (B2.12.5: an UNKNOWN status and doubleword) and opens the monitor.
sub x1, sp, #16
ldxr w2, [x1]
stxr w3, x4, [x1]
stxr w5, w6, [x1]
