// Compare and swap pair at each size, whose comparison succeeds and stores a pair that differs from the
// old one in every byte. Each case loads the pair back, and reaches udf (failing the test) unless the new
// pair was stored.
ldr x0, =0x0123456789abcdef
ldr x1, =0x1032547698badcfe
ldr x2, =0xfedcba9876543210
ldr x3, =0xefcdab8967452301
sub x4, sp, #32
stp x0, x1, [x4]
mov x6, x0
mov x7, x1
caspal x6, x7, x2, x3, [x4]
ldp x8, x9, [x4]
cmp x8, x2
ccmp x9, x3, #0, eq
b.eq _casp_x_stored
udf #0
_casp_x_stored:
sub x4, sp, #48
stp w0, w1, [x4]
mov w6, w0
mov w7, w1
caspl w6, w7, w2, w3, [x4]
ldp w8, w9, [x4]
cmp w8, w2
ccmp w9, w3, #0, eq
b.eq _casp_w_stored
udf #0
_casp_w_stored:
