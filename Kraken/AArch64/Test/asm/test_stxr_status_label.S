# Outcomes: any

// After a store-exclusive to another size, its status is UNKNOWN. A branch to a label whose name
// contains a register's name, here `x3`, reads no register, so it reads nothing UNKNOWN.
sub x1, sp, #32
ldxr x2, [x1]
stxr w3, w4, [x1]
b .L.skip.x3
.L.skip.x3:
mov w3, #42
add w5, w3, #1
