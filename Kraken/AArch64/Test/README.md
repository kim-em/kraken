# Kraken AArch64 Assembly Test Suite

This directory contains the assembly-level test suite used to validate Kraken’s AArch64 semantics against execution under QEMU (`qemu-aarch64`).

Each test, and each fuzzer sequence, compares the registers, the flags, and the bytes of Kraken's
stack mapping: the 800 bytes below the initial `sp`, filled with `0xff`. The harness reads the
mapping back after the code runs, before the next sequence resets it, so a store is checked even
when nothing loads it back (`test_*_readback.S`).

## Writing Tests

Tests are written as sequences of ARM64/AArch64 instructions.

### Handling Undefined Flags

If an instruction leaves flags undefined, exclude them using a preamble comment:
```assembly
# Undefined flags: n, z, c, v
add x1, x1, #10
```

### Symbols Resolved by the Linker

Kraken runs the test under a fake layout, so a test gives the values that the linker supplies for
the GOT and TLS relocation operators, one per preamble comment
`# Resolved: <modifier> <symbol> = <value>`:
```assembly
# Resolved: tprel tv = 0x1240
add x0, x1, :tprel_hi12:tv
```
`<modifier>` is `got`, `gottprel` or `tlsdesc` (the address of the symbol's GOT entry) or `tprel`
(its offset from the thread pointer), and `<value>` a decimal or `0x` hexadecimal integer in the
`Int64` range, optionally negative. The runner rejects a malformed line, a second line for the
same modifier and symbol, and a missing or unused value. Leading whitespace is
allowed. The test compares the final registers with the linked binary under QEMU, so a value is
checked only through the results that depend on it. The values describe the binary only if every
relocation is in range, as AAELF64 requires; GNU ld can truncate some out-of-range GOT and TLS
displacements without an error. GNU ld relaxes the small initial-exec and the TLS-descriptor
sequences of the static test binary, and the runner does not map the GOT that the tiny
initial-exec load reads, so only local-exec TLS runs here; `SemanticsTests.lean` runs the other
sequences.

### Expected Faults

A test can instead expect to end in a fault, on QEMU and in Kraken alike, with `# Expected fault:
alignment` (QEMU raises `SIGBUS` with `si_code` `BUS_ADRALN`, which `qemu-aarch64 -strace` reports, and
Kraken an Alignment fault, with `si_addr` the address of Kraken's fault). `# QEMU CPU: <cpu>` runs a test on
a given QEMU CPU model: the alignment tests use `cortex-a76`, which implements FEAT_LRCPC and FEAT_LSE
but not FEAT_LSE2, as Kraken models. The `#` lines at the top of a test, up to its first instruction, form its preamble; other `#` lines
there are plain comments:
```assembly
# QEMU CPU: cortex-a76
# Expected fault: alignment
sub x1, sp, #15
ldar x0, [x1]
```

### Tests Whose Outcome Is a Choice

A store-exclusive's outcome is a choice: whether a reservation is honoured (`Effects.exclusive_pass`),
and, where Arm leaves it open, whether a misaligned one faults, whether a failing one checks its write
permission, whether one outside its reservation fails early, which way a CONSTRAINED UNPREDICTABLE one
goes, and UNKNOWN values (`Effects.undefined`). With `# Outcomes: any`, QEMU's outcome must be one of
Kraken's: a final state among those `krakenrunner_aarch64 --outcomes` lists, or a fault among its errors.
`--outcomes` follows every resolution of the labelled outcomes and of the choices of a `Bool`, up to 12 in
a run, and resolves the UNKNOWN values to all zeros and to all ones (`alt`): QEMU's state must agree with
a listed state wherever the two resolutions agree. That is sound only if no instruction reads an UNKNOWN
value, so an instruction that reads a register holding one, or loads a byte holding one, is an error
of the whole test ("The outcome depends on an UNKNOWN value"); so are more than 12 choices, more than
1000 instructions, and, as in the fuzzer, any access outside the stack mapping. Kraken predicts no test
with an instruction that reads the PC ("An instruction that reads the PC is not predicted": `adr`, `adrp`,
`bl`, `blr`, and an operand holding a label, other than a branch target), as its layout is not the
binary's, nor one that refers to a label it does not define, such as the runner's `_end`, and models no top-byte-ignore, so an exclusive through a tagged pointer is an error ("Exclusive
access through a tagged pointer (top-byte-ignore) is not modelled"). A test must therefore
not use a mismatched store-exclusive's status or data, though it may overwrite them. The registers an
instruction reads are the registers among its operands, except those it only writes, and its implicit ones
(`krakenrunner_aarch64 --check-reads`, which `fuzz_aarch64.py` runs first, checks them against the
semantics). A fault QEMU raises is an Alignment fault for a `SIGBUS` with `si_code` `BUS_ADRALN`, and a
Data Abort (`Effects.data_abort`) for one with any other, and either only at the address Kraken's fault
names (`si_addr`): an Alignment fault on the PC also raises `SIGBUS` with `BUS_ADRALN`. A `SIGILL` with
`si_code` `ILL_ILLOPC` (QEMU 10.2.1) or `ILL_ILLOPN` (QEMU 7.2 to 10.1) is an UNDEFINED instruction
(`Effects.invalid_opcode`, `# Expected fault: undefined`), only at the instruction where Kraken's
error is: its `si_addr` is the PC, and the error names the instruction's offset from the test's first,
which the harness's binary labels `_kraken_test_start`. QEMU does not otherwise report the faulting PC in
user mode. So that the offset is the binary's, the harness refuses a test with a directive, which Kraken
drops (`stripDirectives`), other than in a `.pushsection` ... `.popsection` block with no instruction
(the TLS tests' variables in `.tbss`), which adds nothing to the code. `# QEMU CPU:` may
then list several CPU models, and the test runs on each: the misaligned store-exclusives run on every
QEMU model that implements the exclusives but not FEAT_LSE2.
```assembly
# QEMU CPU: cortex-a53, cortex-a76
# Outcomes: any
sub x1, sp, #20
stxr w2, x3, [x1]
```

With `# Kraken rejects: <message>`, Kraken must predict no outcome of the test, with an error that starts
with `<message>`, and QEMU does not run it, so it is not assembled.

A CONSTRAINED UNPREDICTABLE form that GNU as assembles (with a warning) but Clang rejects, such as a
store-exclusive whose status register is a transfer register, carries its encoding in a trailing
comment, `stxr w2, x2, [x1]  // .inst 0xc8027c22`: Kraken reads the instruction, and the binary QEMU
runs has the `.inst`. The harness refuses such a comment alone on its line, or on a line with
instructions that Kraken does not read as exactly one (`krakenrunner_aarch64 --lines`); on another line,
such as a `#` comment, it is an ordinary comment.

Every test starts with the exclusive monitor clear (`clrex`), as Kraken's initial state has it
(`MachineData.excl = .openAccess`).

## Running Tests

Ensure you have an AArch64 cross-assembler/linker (`gcc-aarch64-linux-gnu` or `clang` + `lld`), `qemu-user` (`qemu-aarch64`), and the runner built (`lake build krakenrunner_aarch64`).

### Execution Commands
```bash
# Run all AArch64 tests
python3 Kraken/AArch64/Test/asm_tests.py Kraken/AArch64/Test/asm

# Run a specific test
python3 Kraken/AArch64/Test/asm_tests.py Kraken/AArch64/Test/asm/test_add.S

# Manual inspection of Kraken output
./.lake/build/bin/krakenrunner_aarch64 Kraken/AArch64/Test/asm/test_add.S
```

The tests and the fuzzer assemble with `-march=armv8-a+rcpc+lse`, for `ldapr` (FEAT_LRCPC) and the atomic
memory operations (FEAT_LSE), which `cortex-a76` implements.

The fuzzer's initial state (zero registers, `0xff` memory) would send nearly every compare and swap down
its failed-comparison path, and leave some atomic operations byte-identical, so `test_*_readback.S` seed
their operands: each atomic operation changes every byte it stores, and each compare and swap whose
comparison succeeds checks that it stored the new value, reaching `udf` otherwise.

Kraken's initial state has no pointer authentication (`MachineData.pauth = none`), so both
`asm_tests.py` and `fuzz_aarch64.py` run `qemu-aarch64 -cpu cortex-a76` (unless a test names its
CPUs), which has no FEAT_PAuth either, rather than whichever CPU qemu picks by default. On it, `paciasp`, `autiasp` and the other
PAC hints are `nop`s, which `test_pac_hints.S` checks: under `-cpu max`, which has FEAT_PAuth, it
fails (`autiasp` raises SIGILL). Kraken's semantics with FEAT_PAuth (`MachineData.pauth = some _`)
are tested in `SemanticsTests.lean` against a stand-in PAC function, not on hardware: qemu's PAC
algorithm uses keys that the program cannot read.

## Differential Fuzzing

`fuzz_aarch64.py` runs semi-random sequences of instructions under qemu, checking them
against Kraken semantics. More details are in `Kraken/X64/Test/README.md`.

Each batch also has `--choices` (by default 10) load-exclusive/store-exclusive pairs, each after
four random initializations. A pair's outcome is a choice, so Kraken runs it whole and lists every
final state it allows (`krakenrunner_aarch64 --outcomes` does the same for one file): the outcome of
the store-exclusive's labelled choice (`Effects.exclusive_pass`), every branch of its unlabelled ones,
and its UNKNOWN values, as for `# Outcomes: any`. QEMU's state must be one of them. The first
pair of a batch, and two in five of the rest, match the load-exclusive's address, size and number of
registers; the others are another store-exclusive at its address (of its size and another number of
registers among them), or any aligned store-exclusive up to 64 bytes above. The run fails if no pair of
a batch reaches the labelled choice, which the first always should. A pair that may also end in a fault (the Data Abort of a store-exclusive with another
number of registers) would end the whole batch if QEMU took it, so it runs alone instead, as a test with
`# Outcomes: any` from Kraken's initial registers, where QEMU's fault must be among Kraken's.

```bash
# Default run; reports the pool size and the mnemonics run least often.
python3 Kraken/AArch64/Test/fuzz_aarch64.py --batches 1 --batch-size 50
#   pool: 97 mnemonics
#   batch 1/1: 50 seqs, 90 seq/s, 0 failures
#   never accepted into a sequence (jumps, or every form faults): b, b.al, b.ls, b.nv, b.vc, bl, blr, br, ret
#   least run: ldursb (1), b.cc (1), b.pl (2), b.ne (2), b.gt (2)
# (the fuzzer runs straight-line code only: a branch is accepted only when it is not taken)

# Fuzz only mnemonics that start with one of the given prefixes.
python3 Kraken/AArch64/Test/fuzz_aarch64.py --only ldr,str

# Reports what would be included in the pool (e.g., {"pool":["ldr","ldrb","ldrh","ldrsb","ldrsh","ldrsw"],"runs":{},"seqs":[]})
echo '{"seed": 42, "count": 0, "length": 12, "only": ["ldr"]}' | ./.lake/build/bin/krakenrunner_aarch64 --generate
```
