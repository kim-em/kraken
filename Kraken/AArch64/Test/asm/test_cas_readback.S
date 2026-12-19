// Compare and swap at each size and ordering, whose comparison succeeds and stores a value that differs
// from the old one in every byte. Each case loads the location back, and reaches udf (failing the test)
// unless the new value was stored.
ldr x1, =0x0123456789abcdef
ldr x2, =0xfedcba9876543210
sub x3, sp, #16
str x1, [x3]
mov x4, x1
cas x4, x2, [x3]
ldr x9, [x3]
cmp x9, x2
b.eq _cas_x_stored
udf #0
_cas_x_stored:
sub x3, sp, #32
str x1, [x3]
mov w5, w1
casal w5, w2, [x3]
ldr w9, [x3]
cmp w9, w2
b.eq _cas_w_stored
udf #0
_cas_w_stored:
// The byte and halfword forms compare only the low bits of Ws.
sub x3, sp, #48
str x1, [x3]
mov x6, x1
casab w6, w2, [x3]
ldrb w9, [x3]
cmp w9, w2, uxtb
b.eq _cas_b_stored
udf #0
_cas_b_stored:
sub x3, sp, #64
str x1, [x3]
mov x7, x1
caslh w7, w2, [x3]
ldrh w9, [x3]
cmp w9, w2, uxth
b.eq _cas_h_stored
udf #0
_cas_h_stored:
