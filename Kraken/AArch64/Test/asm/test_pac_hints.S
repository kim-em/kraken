# Undefined flags: n, z, c, v

// BTI landing pads change nothing
bti c
bti j
bti jc

// Signing and then authenticating x30 with the same key and sp gives it back, with or without
// FEAT_PAuth (x30 is a user address: its PAC field and bit 55 are clear)
mov x30, #0x1234
movk x30, #0x40, lsl #16
paciasp
autiasp
pacibsp
autibsp

// Signing, saving and restoring the signed value, then authenticating at the same sp
paciasp
sub sp, sp, #16
str x30, [sp]
mov x30, xzr
ldr x30, [sp]
add sp, sp, #16
autiasp

// The saved slot holds the signed value only with FEAT_PAuth, so overwrite it with the
// authenticated one, which is the same on every CPU
str x30, [sp, #-16]
