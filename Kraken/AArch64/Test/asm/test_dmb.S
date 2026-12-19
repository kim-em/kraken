// Barriers order memory accesses but change no register, flag or memory
str x1, [sp, #-16]!
dmb oshld
dmb oshst
dmb osh
dmb nshld
dmb nshst
dmb nsh
dmb ishld
dmb ishst
dmb ish
dmb ld
dmb st
dmb sy
ldr x2, [sp], #16
