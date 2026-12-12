# The SDM's recommended multi-byte NOPs, which Kraken reads as `nop N`.
data16 nop
nopl (%rax)
{disp8} nopl 0(%rax)
{disp8} nopl 0(%rax,%rax,1)
{disp8} nopw 0(%rax,%rax,1)
{disp32} nopl 0(%rax)
{disp32} nopl 0(%rax,%rax,1)
{disp32} nopw 0(%rax,%rax,1)
movq $1, %rax
