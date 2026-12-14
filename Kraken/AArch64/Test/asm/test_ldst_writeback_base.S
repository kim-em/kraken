# Undefined flags: n, z, c, v

// Pre/post-indexed loads and stores whose base is a general-purpose register (x9) rather than sp
sub sp, sp, #64
mov x9, sp

// Pre-index store, then post-index store with a negative offset
str x1, [x9, #16]!
str x2, [x9], #-8
ldr x10, [sp, #16]
ldr x11, [sp, #8]

// Post-index loads walking up the frame
ldr x12, [x9], #8
ldr x13, [x9], #8

// Pre-index pair store and load, then a post-index pair load with a negative offset
stp x3, x4, [x9, #16]!
ldp x14, x15, [x9, #-16]!
ldp x16, x17, [x9], #-16

// Byte, halfword and signed word forms
strb w5, [x9, #1]!
strh w6, [x9], #3
ldrb w18, [x9, #-4]!
ldrsh x19, [x9], #2
ldrsw x20, [x9, #-2]!
ldrsb w21, [x9], #-1

// Signed word pair with writeback
stp w7, w8, [x9, #8]!
ldpsw x22, x23, [x9], #8

add sp, sp, #64
