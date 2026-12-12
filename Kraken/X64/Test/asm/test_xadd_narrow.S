# Test exchange and add on 16-bit and 8-bit registers, which keep the upper bits
# Tests: xaddw, xaddb (including high byte registers)

movq $0xAABBCCDD00001234, %rsi
movq $0xEEFF00110000F00F, %rdi
xaddw %si, %di                   # rsi low 16 = 0xF00F, rdi low 16 = 0x0243, CF = 1
movq $0x1188, %rax
xaddb %ah, %al                   # ah = 0x88, al = 0x99
