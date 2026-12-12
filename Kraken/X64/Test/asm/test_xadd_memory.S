# Test exchange and add with a memory destination
# Tests: xaddq/xaddb to memory, and a source register that is also the address base

movq $0x10, %r8
pushq $0x20
xaddq %r8, (%rsp)                # r8 = 0x20, (%rsp) = 0x30
xaddb %r8b, (%rsp)               # r8b = 0x30, (%rsp) low byte = 0x50
movq (%rsp), %r10                # r10 = 0x50

# The address uses the source register before it receives the old destination
movq %rsp, %r9
xaddq %r9, (%r9)                 # (%rsp) = 0x50 + rsp, r9 = 0x50
popq %r11
subq %rsp, %r11                  # r11 = 0x50 + 8 (pop moved rsp up by 8)
