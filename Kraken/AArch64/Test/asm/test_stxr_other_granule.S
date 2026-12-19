# Outcomes: any

// A store-exclusive to an address in another 2048-byte granule than its load-exclusive's is CONSTRAINED
// UNPREDICTABLE too (B2.12.5 requires no address check): an UNKNOWN status, the data of both accesses
// UNKNOWN, and the monitor UNKNOWN. QEMU fails, storing nothing. 0xcafe000 (in Kraken's stack mapping,
// below the initial sp 0xcafe200) is a granule boundary. The second pair uses other addresses, so that no
// instruction reads an UNKNOWN byte.
mov x1, #0xe000
movk x1, #0xcaf, lsl #16
sub x2, x1, #8
ldxr x3, [x2]
stxr w4, x5, [x1]
add x6, x1, #16
sub x7, x1, #24
ldxr w8, [x6]
stxr w9, w10, [x7]
