// A store-exclusive after a reservation in another 2048-byte granule fails, with status 1. 0xcafe000
// (in Kraken's stack mapping, below the initial sp 0xcafe200) is a granule boundary.
mov x1, #0xe000
movk x1, #0xcaf, lsl #16
sub x2, x1, #8
ldxr x3, [x2]
stxr w4, x5, [x1]
ldxr w6, [x1]
stxr w7, w8, [x2]
