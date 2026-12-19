# Outcomes: any

// After a store-exclusive to another size, its status is UNKNOWN. An instruction that only writes the
// register reads nothing UNKNOWN, so the status may be overwritten and the new value used.
sub x1, sp, #32
ldxr x2, [x1]
stxr w3, w4, [x1]
mov w3, #42
add w5, w3, #1
