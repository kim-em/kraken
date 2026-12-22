#!/usr/bin/env python3
import argparse
import itertools
import json
import os
import re
import random
import resource
import shutil
import signal
import struct
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

BIN_DIR = Path(__file__).resolve().parent.parent.parent.parent / ".lake/build/bin"
KRAKEN_RUNNER_AARCH64 = BIN_DIR / "krakenrunner_aarch64"
KRAKEN_RUNNER = KRAKEN_RUNNER_AARCH64

REGS = [f"x{i}" for i in range(31)] + ["sp"]
FLAG_MAP = {"n": 31, "z": 30, "c": 29, "v": 28}
TIMEOUT_SECONDS = 50
# The CPU qemu emulates, unless a test names others (`# QEMU CPU:`): one without FEAT_PAuth, like
# Kraken's initial state (`MachineData.pauth = none`), with FEAT_LRCPC and FEAT_LSE (`-march`).
# Named explicitly, so that the tests do not depend on which CPU qemu picks by default.
QEMU_CPU = "cortex-a76"
# Kraken's initial sp and its stack mapping [STACK - STACK_SIZE, STACK), filled with 0xff
# (`stackLocation` in KrakenRunnerAArch64.lean; `stackSize` and `initStack` in Kraken/Fuzzer.lean).
STACK = 0xcafe200
STACK_SIZE = 800
# The registers and nzcv, then a snapshot of the stack mapping.
REG_BYTES = (len(REGS) + 1) * 8
STATE_BYTES = REG_BYTES + STACK_SIZE
STACK_SECTION = f""".section .stack, "aw", @nobits
.space {STACK_SIZE}"""
LD_STACK = f"--section-start=.stack={STACK - STACK_SIZE:#x}"

class Color:
    GREEN = "\033[92m"
    RED = "\033[91m"
    CYAN = "\033[96m"
    BOLD = "\033[1m"
    RESET = "\033[0m"

def generate_random_regs(rng: random.Random) -> Dict[str, int]:
    init_regs = {}
    for r in REGS:
        if r == "sp":
            init_regs[r] = STACK
        else:
            init_regs[r] = rng.randint(0, (1 << 64) - 1)
    return init_regs

def mov_imm(reg: str, value: int) -> str:
    """`movz`/`movk` instructions that set `reg` to the 64-bit `value`."""
    chunks = [(value >> s) & 0xffff for s in range(0, 64, 16)]
    movs = [f"movz {reg}, #{chunks[0]}"]
    movs += [f"movk {reg}, #{c}, lsl #{i * 16}" for i, c in enumerate(chunks) if i and c]
    return "\n    ".join(movs)

def adr_label(reg: str, label: str) -> str:
    """`adrp`/`add` instructions that set `reg` to the address of `label` (+/- 4 GiB)."""
    return f"adrp {reg}, {label}\n    add {reg}, {reg}, :lo12:{label}"

def reset_state() -> str:
    """Assembly that sets up Kraken's initial state (`initData` in KrakenRunnerAArch64.lean): sp = STACK,
    nzcv = 0, tpidr_el0 = 0, the stack filled with 0xff, the exclusive monitor clear, and all other GPRs
    zero."""
    zero_gprs = "\n    ".join(f"mov x{i}, #0" for i in range(31))
    return f"""
    {mov_imm("x0", STACK)}
    mov sp, x0
    sub x0, x0, #{STACK_SIZE}
    mov x1, #-1
    mov x2, #{STACK_SIZE // 16}
1:  stp x1, x1, [x0], #16
    subs x2, x2, #1
    b.ne 1b
    msr nzcv, xzr
    msr tpidr_el0, xzr
    clrex
    {zero_gprs}
"""

def save_state(out: str) -> str:
    """Assembly that stores the machine state (STATE_BYTES bytes) at `out`, in the layout
    `parse_raw_state` reads: the registers, then the stack mapping, before a later `reset_state`
    refills it. Clobbers x0-x4, nzcv, and tpidr_el0. Like `reset_state`, it loads no literals
    (see `batch_case`)."""
    saves = [
        "msr tpidr_el0, x0",
        adr_label("x0", out),
        "str x1, [x0, #8]",
    ]
    saves += [f"stp x{i}, x{i + 1}, [x0, #{i * 8}]" for i in range(2, 30, 2)]
    saves += [
        "str x30, [x0, #240]",
        "mrs x1, tpidr_el0",
        "str x1, [x0, #0]",
        "mov x1, sp",
        "mrs x2, nzcv",
        "stp x1, x2, [x0, #248]",
        f"add x0, x0, #{REG_BYTES}",
        mov_imm("x1", STACK - STACK_SIZE),
        f"mov x2, #{STACK_SIZE // 16}",
        "1: ldp x3, x4, [x1], #16",
        "stp x3, x4, [x0], #16",
        "subs x2, x2, #1",
        "b.ne 1b",
    ]
    return "\n    " + "\n    ".join(saves) + "\n"

# `ldr Rt, =value` and `ldrsw Xt, =value`, Kraken's literal-pool loads, with every register
# spelling `Print.regOrZr` produces.
LITERAL_LOAD = re.compile(r"^\s*(ldr|ldrsw)\s+([xw](?:\d+|zr))\s*,\s*=\s*(.+?)\s*$", re.MULTILINE)

def batch_case(seq: str, out: str, case: int) -> str:
    """Case number `case` of a batch binary: `seq` from Kraken's initial state, saving the final
    state at `out`. Each `ldr Rt, =value` in `seq` becomes a load of a literal of the case's own,
    placed after the case: Clang shares one literal for a value throughout a file, even across
    `.ltorg` and out of the load's 1 MiB reach, and then misencodes the load. Any other `=` in
    `seq` is an error."""
    lits = []
    def own_literal(m: re.Match) -> str:
        mnemonic, reg, value = m.groups()
        label = f".Lcase{case}_lit{len(lits)}"
        size = ".quad" if mnemonic == "ldr" and reg[0] == "x" else ".word"
        lits.append(f"{label}: {size} {value}")
        return f"{mnemonic} {reg}, {label}"
    rewritten = LITERAL_LOAD.sub(own_literal, seq)
    if "=" in rewritten:
        raise ValueError(f"batch_case cannot give this sequence's literal loads their own literals:\n{seq}")
    body = reset_state() + rewritten + save_state(out)
    if lits:
        body += "    b 1f\n    .balign 8\n" + "\n".join(lits) + "\n1:\n"
    return body

# A case whose literals are the same in every copy of it, loaded into each register spelling:
# the fuzzer runs it first and last in each batch, to check the harness at the cases farthest apart.
BATCH_SENTINEL = """ldr x1, =0x0123456789abcdef
ldr xzr, =0x0123456789abcdef
ldr w2, =0x12345678
ldr wzr, =0x12345678"""

def write_and_exit(buf: str, nbytes: int) -> str:
    """Assembly that writes the `nbytes` bytes at label `buf` to stdout, then exits with status 0."""
    return f"""
    mov x0, #1          // stdout
    {adr_label("x1", buf)}
    {mov_imm("x2", nbytes)}
    mov x8, #64         // __NR_write
    svc #0
    mov x0, #0
    mov x8, #93         // __NR_exit
    svc #0
"""

# The label at the test's first instruction in the hardware binary.
TEST_START = "_kraken_test_start"

def get_boilerplate(instruction_text: str) -> str:
    load_gprs = "\n    ".join(f"ldr x{i}, [x0, #{i * 8}]" for i in range(1, 31))
    return f"""
.bss
.align 8
_init_state: .space 248
_final_state: .space {STATE_BYTES}
{STACK_SECTION}

.text
.globl _start
_start:
{reset_state()}
    # Read 248 bytes (31 x 8 bytes) of initial register values from stdin
    mov x0, #0          // stdin (fd 0)
    ldr x1, =_init_state
    mov x2, #248        // length 31 * 8
    mov x8, #63         // __NR_read on arm64
    svc #0

    # Load initial register values into x1..x30, then x0
    ldr x0, =_init_state
    {load_gprs}
    ldr x0, [x0, #0]

{TEST_START}:
# --- Test Code Start ---
{instruction_text}
# --- Test Code End ---
{save_state("_final_state")}
{write_and_exit("_final_state", STATE_BYTES)}
"""

@dataclass
class ExecutionState:
    regs: Dict[str, int]
    flags: Dict[str, bool]
    # The bytes of the stack mapping [STACK - STACK_SIZE, STACK).
    mem: List[int]
    # For a state Kraken allows with UNKNOWN values: the same state with them all ones, where this one has
    # them all zeros. A state agrees with it where the two agree.
    alt: Optional[dict] = None

def parse_raw_state(raw_bytes: bytes) -> ExecutionState:
    fmt = f"<{len(REGS)}Q Q"
    unpacked = struct.unpack(fmt, raw_bytes[:REG_BYTES])
    reg_values = unpacked[:-1]
    nzcv = unpacked[-1]

    return ExecutionState(
        regs=dict(zip(REGS, reg_values)),
        flags={name: bool(nzcv & (1 << bit)) for name, bit in FLAG_MAP.items()},
        mem=list(raw_bytes[REG_BYTES:STATE_BYTES]),
    )

def find_tool(names: List[str]) -> Optional[str]:
    for name in names:
        path = shutil.which(name)
        if path:
            return path
    return None

def find_elan_lld() -> Optional[str]:
    elan_dir = Path.home() / ".elan"
    if elan_dir.exists():
        for lld_path in elan_dir.rglob("ld.lld"):
            if lld_path.is_file() and os.access(lld_path, os.X_OK):
                return str(lld_path)
    return None

# The extensions of the instructions Kraken models beyond Armv8.0 (FEAT_LRCPC: `ldapr`; FEAT_LSE: the
# atomic memory operations).
MARCH = "-march=armv8-a+rcpc+lse"

def get_assembler() -> Optional[List[str]]:
    as_bin = find_tool(["aarch64-linux-gnu-as", "aarch64-none-elf-as"])
    if as_bin:
        return [as_bin, MARCH]
    clang_bin = find_tool(["clang", "clang-19", "clang-18", "clang-17", "clang-16"])
    if clang_bin:
        # Assembled as written, not preprocessed, as GNU as does: the binary is the text Kraken checked.
        return [clang_bin, "--target=aarch64-linux-gnu", MARCH, "-c", "-x", "assembler"]
    return None

def get_linker() -> Optional[List[str]]:
    ld_bin = find_tool(["aarch64-linux-gnu-ld", "aarch64-none-elf-ld", "ld.lld", "lld"])
    if ld_bin:
        return [ld_bin]
    elan_lld = find_elan_lld()
    if elan_lld:
        return [elan_lld]
    return None

# A line `<labels> <instruction> // .inst 0x<encoding>` is assembled as `<labels> .inst 0x<encoding>` for
# QEMU, and read by Kraken as `<labels> <instruction>`: for a CONSTRAINED UNPREDICTABLE form that GNU as
# assembles (with a warning) but Clang rejects (`hardware_source`).
# The comment is the one the line's first `//` opens, and it is exactly the encoding: any other is an
# ordinary comment, and does not change the binary.
ENCODING = re.compile(r"[ \t]*(\.inst[ \t]+0x[0-9a-f]+)[ \t]*")

def other_section_lines(lines: List[str], data: dict) -> Set[int]:
    """The lines of each `.pushsection` ... `.popsection` block of `lines` that holds no instruction, the
    two directives included: such a block puts data and labels in another section (as the TLS tests put
    their variables in `.tbss`), so it neither moves the test's instructions nor adds bytes to its code.
    Kraken drops its directives and sees its labels, which take no space. A block that holds an
    instruction, or that is not closed, is not one."""
    starts = {start for start, _, _ in data["instructions"]}
    allowed: Set[int] = set()
    opened: Optional[int] = None
    for n, line in enumerate(lines, 1):
        word = line.strip().split(None, 1)[0] if line.strip() else ""
        if word == ".pushsection" and opened is None:
            opened = n
        elif word == ".popsection" and opened is not None:
            if not any(opened <= k <= n for k in starts):
                allowed.update(range(opened, n + 1))
            opened = None
    return allowed

def hardware_source(asm_path: Path) -> Tuple[Optional[str], Optional[str]]:
    """The test `asm_path` as QEMU runs it, or why it cannot be the program Kraken runs. Kraken says where its
    directives and instructions are (`krakenrunner_aarch64 --lines`). A directive, which Kraken drops, could
    move the binary's instructions from the offsets Kraken's errors name, or add bytes Kraken does not run.
    An encoding (`ENCODING`) replaces the instruction of its line, which must be exactly one instruction. On
    a line with no instruction, such as a `#` comment, it is an ordinary comment, unless the line is only
    the encoding, which would encode nothing."""
    try:
        res = subprocess.run([KRAKEN_RUNNER_AARCH64, "--lines", asm_path], capture_output=True, check=True,
                             timeout=TIMEOUT_SECONDS)
    except subprocess.CalledProcessError as e:
        return None, f"Kraken Error:\n{(e.stderr or b'').decode(errors='replace').strip()}"
    data = json.loads(res.stdout)
    lines = asm_path.read_text().split("\n")
    directives = [n for n in data["directives"] if n not in other_section_lines(lines, data)]
    if directives:
        return None, ("Kraken drops these directives, so the binary would not be the program Kraken runs:\n" +
                      "\n".join(f"{n}: {lines[n - 1]}" for n in directives))
    bare = []
    for n, line in enumerate(lines, 1):
        code, opened, comment = line.partition("//")
        if opened and (m := ENCODING.fullmatch(comment)):
            spans = [(start, column, end) for start, column, end in data["instructions"] if start <= n <= end]
            if len(spans) == 1 and spans[0][0] == spans[0][2] == n:
                lines[n - 1] = line[:spans[0][1]] + m.group(1)
            elif spans or not code.strip():
                bare.append(f"{n}: {line}")
    if bare:
        return None, ("These `// .inst` comments have no single instruction of their line to encode:\n" +
                      "\n".join(bare))
    return "\n".join(lines), None

def compile_test_binary(asm_path: Path, tmp_dir: Path) -> Tuple[Optional[Path], Optional[str]]:
    source, refused = hardware_source(asm_path)
    if refused:
        return None, refused
    as_cmd = get_assembler()
    ld_cmd = get_linker()

    if not as_cmd or not ld_cmd:
        return None, "Missing assembler or linker tools."

    s_file = tmp_dir / asm_path.name
    obj_file = tmp_dir / f"{asm_path.stem}.o"
    bin_file = tmp_dir / f"{asm_path.stem}.bin"

    full_source = get_boilerplate(source)
    s_file.write_text(full_source)

    try:
        subprocess.run(as_cmd + ["-o", str(obj_file), str(s_file)], check=True, capture_output=True)
        subprocess.run(ld_cmd + [LD_STACK, "-o", str(bin_file), str(obj_file)], check=True, capture_output=True)
        return bin_file, None
    except subprocess.CalledProcessError as e:
        err = (e.stderr or b"").decode(errors="replace").replace(str(tmp_dir), "...").strip()
        prologue_len = full_source.split("# --- Test Code Start ---")[0].count("\n") + 1
        line_nr_adjusted_err = re.sub(r":(\d+):", lambda m: f":{int(m.group(1)) - prologue_len}:", err)
        return None, f"Compilation Error ({e.cmd[0]}):\n{line_nr_adjusted_err}"

def no_core_dump() -> None:
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

def run_qemu(bin_file: Path, qemu_bin: str, init_regs: Dict[str, int], cpu: Optional[str],
             strace: bool = False) -> subprocess.CompletedProcess:
    raw_input = struct.pack("<31Q", *[init_regs[f"x{i}"] for i in range(31)])
    strace_args = ["-strace"] if strace else []
    return subprocess.run([qemu_bin, "-cpu", cpu or QEMU_CPU, *strace_args, str(bin_file)], input=raw_input,
                          capture_output=True, timeout=TIMEOUT_SECONDS, preexec_fn=no_core_dump)

def qemu_signal(res: subprocess.CompletedProcess) -> Tuple[int, int]:
    """The `si_code` and `si_addr` of the signal that ends QEMU's run `res`, traced (`run_qemu`'s
    `strace`), which `-strace` reports, as in
    `--- SIGBUS {si_signo=SIGBUS, si_code=1, si_addr=0x000000000cafe1f4} ---`. Neither `-strace` nor
    `-d int` reports the faulting PC in user mode."""
    code, addr = re.findall(r"si_code=(\d+), si_addr=(0x[0-9a-f]+)", res.stderr.decode(errors="replace"))[-1]
    return int(code), int(addr, 16)

def run_real_aarch64_qemu(bin_file: Path, qemu_bin: str, init_regs: Dict[str, int], cpu: Optional[str] = None) -> Tuple[Optional[ExecutionState], Optional[str]]:
    res = run_qemu(bin_file, qemu_bin, init_regs, cpu)
    if res.returncode != 0:
        err = res.stderr.decode(errors="replace").strip()
        return None, f"QEMU AArch64 Error ({qemu_bin}, exit {res.returncode}):\n{err}"
    return parse_raw_state(res.stdout), None

def run_kraken_aarch64(path: Path, init_regs: Dict[str, int], tmp_dir: Path) -> Tuple[Optional[ExecutionState], Optional[str]]:
    tmp_json = tmp_dir / f"init_{random.randint(0, 1000000)}.json"
    tmp_json.write_text(json.dumps(init_regs))

    try:
        res = subprocess.run([KRAKEN_RUNNER_AARCH64, path, str(tmp_json)], capture_output=True, check=True, timeout=TIMEOUT_SECONDS)
        data = json.loads(res.stdout)
        return ExecutionState(regs=data["regs"], flags=data["flags"], mem=data["mem"]), None
    except subprocess.CalledProcessError as e:
        return None, f"Kraken Error:\n{(e.stderr or b'').decode(errors='replace').strip()}"
    except subprocess.TimeoutExpired as e:
        return None, f"Kraken Error: {e}\nStderr:\n{(e.stderr or b'').decode(errors='replace').strip()}"
    except Exception as e:
        return None, f"Kraken Error: {e}"
    finally:
        if tmp_json.exists():
            tmp_json.unlink()

def run_kraken_aarch64_outcomes(path: Path, init_regs: Dict[str, int], tmp_dir: Path) -> Tuple[Optional[Tuple[List[ExecutionState], List[str]]], Optional[str]]:
    """Every outcome Kraken allows (`--outcomes`): its final states and its errors."""
    tmp_json = tmp_dir / f"init_{random.randint(0, 1000000)}.json"
    tmp_json.write_text(json.dumps(init_regs))
    try:
        res = subprocess.run([KRAKEN_RUNNER_AARCH64, "--outcomes", path, str(tmp_json)], capture_output=True,
                             check=True, timeout=TIMEOUT_SECONDS)
        data = json.loads(res.stdout)
        return ([ExecutionState(**s) for s in data["states"]], data["errors"]), None
    except subprocess.CalledProcessError as e:
        return None, f"Kraken Error:\n{(e.stderr or b'').decode(errors='replace').strip()}"
    finally:
        if tmp_json.exists():
            tmp_json.unlink()

def get_preamble(path: Path) -> Dict[str, str]:
    """The `# Key: value` lines among the `#` comment lines (and blank lines) at the top of a test."""
    preamble = {}
    for line in path.read_text().splitlines():
        if not line.strip():
            continue
        if not line.startswith("#"):
            break
        m = re.fullmatch(r"# ([A-Za-z ]+): (.*)", line)
        if m:
            preamble[m.group(1)] = m.group(2).strip()
    return preamble

def get_undefined_flags(path: Path) -> List[str]:
    raw_flags = get_preamble(path).get("Undefined flags", "")
    return [f.strip() for f in raw_flags.split(",") if f.strip()]

# `si_code` of a misaligned access's SIGBUS (`<asm-generic/siginfo.h>`). QEMU reports it for an Alignment
# fault, as for test_align_ldxr on cortex-a76.
BUS_ADRALN = 1
# `si_code`s of an illegal instruction's SIGILL (`<asm-generic/siginfo.h>`), which QEMU reports for `udf`:
# `ILL_ILLOPC` on QEMU 10.2.1, which these tests run on, and `ILL_ILLOPN` on QEMU 7.2 to 10.1 (as on
# 7.2.22).
ILL_ILLOPC = 1
ILL_ILLOPN = 2

# The faults a test may expect (`# Expected fault: <kind>`): QEMU's signal, which values of its `si_code`
# fit, and the start of Kraken's error, which names the address that QEMU's `si_addr` must be
# (`kraken_fault_address`).
FAULTS = {"alignment": (signal.SIGBUS, lambda code: code == BUS_ADRALN, "Data Abort: Alignment fault"),
          # An external abort or an IMPLEMENTATION DEFINED MMU fault (`Effects.data_abort`), a SIGBUS
          # with any other `si_code`. QEMU has not been seen to raise one in these tests.
          "data abort": (signal.SIGBUS, lambda code: code != BUS_ADRALN, "Data Abort on "),
          # An UNDEFINED instruction (`Effects.invalid_opcode`), whose `si_addr` is its PC.
          "undefined": (signal.SIGILL, lambda code: code in (ILL_ILLOPC, ILL_ILLOPN), "#UD: Invalid opcode")}

def symbol_address(elf: Path, name: str) -> int:
    """The value of the symbol `name` in the symbol table of the ELF64 little-endian file `elf`."""
    data = elf.read_bytes()
    (shoff,) = struct.unpack_from("<Q", data, 0x28)
    shentsize, shnum = struct.unpack_from("<HH", data, 0x3a)
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + i * shentsize) for i in range(shnum)]
    for _, sh_type, _, _, offset, size, link, _, _, entsize in sections:
        if sh_type == 2:  # SHT_SYMTAB
            strtab = sections[link][4]
            for entry in range(offset, offset + size, entsize):
                st_name, _, _, _, value, _ = struct.unpack_from("<IBBHQQ", data, entry)
                if data[strtab + st_name:data.index(b"\0", strtab + st_name)] == name.encode():
                    return value
    raise KeyError(name)

def kraken_fault_address(error: str, test_start: int) -> Optional[int]:
    """The address that Kraken's fault `error` names: an access's (`... access at 0x...`), or an UNDEFINED
    instruction's, by its offset from the test's first instruction, at `test_start` in the hardware binary
    (`... at offset <n>`, as a test has no directives that Kraken drops: `hardware_source`)."""
    if m := re.search(r"access at (0x[0-9a-f]+)", error):
        return int(m.group(1), 16)
    if m := re.search(r"at offset (-?\d+)$", error):
        return test_start + int(m.group(1))
    return None

def qemu_faults(res: subprocess.CompletedProcess, bin_file: Path, errors: List[str]) -> List[str]:
    """The faults (`FAULTS`) that end QEMU's traced run `res` of `bin_file`, by its exit status and its
    signal's `si_code` and `si_addr` (`qemu_signal`), that one of Kraken's `errors` names, at that address.
    (An Alignment fault on the PC also raises SIGBUS with `BUS_ADRALN`, at the PC.)"""
    if res.returncode >= 0:
        return []
    code, addr = qemu_signal(res)
    test_start = symbol_address(bin_file, TEST_START)
    return [f for f, (sig, fits, msg) in FAULTS.items() if res.returncode == -sig and fits(code) and
            any(msg in e and kraken_fault_address(e, test_start) == addr for e in errors)]

def test_file_fault(path: Path, fault: str, cpu: Optional[str], bin_file: Path, qemu_bin: str,
                    tmp_dir: Path, iterations: int, base_seed: int) -> Tuple[bool, str]:
    """Checks that QEMU and Kraken both end the test in the fault `fault`."""
    sig, _, kraken_msg = FAULTS[fault]
    rng = random.Random(base_seed)
    for iter_idx in range(1, iterations + 1):
        init_regs = generate_random_regs(rng)
        res = run_qemu(bin_file, qemu_bin, init_regs, cpu, strace=True)
        kraken, kraken_err = run_kraken_aarch64(path, init_regs, tmp_dir)
        problems = []
        if kraken is not None or kraken_msg not in (kraken_err or ""):
            problems.append(f"Kraken did not report '{kraken_msg}': {kraken_err or 'it completed'}")
        elif fault not in qemu_faults(res, bin_file, [kraken_err]):
            problems.append(f"QEMU exited with {res.returncode}, expected the {fault} fault (signal {sig.name}) "
                            f"at Kraken's address: {kraken_err}")
        if problems:
            print(f"{path.name:50} [{Color.RED}FAIL{Color.RESET}]")
            return False, f"Iteration {iter_idx}:\n" + "\n".join(problems)
    print(f"{path.name:50} [{Color.GREEN}PASS{Color.RESET}]")
    return True, ""

def test_file_rejected(path: Path, message: str, tmp_dir: Path) -> Tuple[bool, str]:
    """Checks that Kraken allows no outcome of the test, with an error starting with `message`: either for
    the whole run (`--outcomes` fails), or as the only outcomes. For tests that Kraken must refuse to predict
    (`# Kraken rejects: <message>`); QEMU does not run them."""
    allowed, kraken_err = run_kraken_aarch64_outcomes(path, generate_random_regs(random.Random(0)), tmp_dir)
    if allowed:
        states, errors = allowed
        ok = not states and errors and all(e.startswith(message) for e in errors)
        problem = None if ok else f"Kraken allows {len(states)} states, with errors {errors}"
    else:
        ok = message in kraken_err
        problem = None if ok else kraken_err
    print(f"{path.name:50} [{Color.GREEN + 'PASS' if ok else Color.RED + 'FAIL'}{Color.RESET}]")
    return ok, problem or ""

def outcome_problem(path: Path, bin_file: Path, qemu_bin: str, init_regs: Dict[str, int], cpu: Optional[str],
                    tmp_dir: Path, undefined_flags: List[str]) -> Optional[str]:
    """Why QEMU's outcome of the test `path` (compiled to `bin_file`) from `init_regs` on `cpu` is not one
    of Kraken's, or `None` if it is: a final state Kraken allows, or a fault among Kraken's errors
    (`FAULTS`)."""
    res = run_qemu(bin_file, qemu_bin, init_regs, cpu, strace=True)
    allowed, kraken_err = run_kraken_aarch64_outcomes(path, init_regs, tmp_dir)
    if kraken_err:
        return kraken_err
    states, errors = allowed
    if res.returncode == 0:
        real = parse_raw_state(res.stdout)
        diffs = [compare_states(real, s, undefined_flags) for s in states]
        return None if any(not d for d in diffs) else (
            f"QEMU's final state is none of Kraken's {len(states)} (errors: {errors}):\n" +
            "\n--\n".join("\n".join(d) for d in diffs))
    if qemu_faults(res, bin_file, errors):
        return None
    return f"QEMU exited with {res.returncode}, and Kraken's errors are {errors}"

def test_file_outcomes(path: Path, cpus: List[Optional[str]], bin_file: Path, qemu_bin: str, tmp_dir: Path,
                       iterations: int, base_seed: int) -> Tuple[bool, str]:
    """Checks that QEMU's outcome, on each of `cpus`, is one of Kraken's (`outcome_problem`). For tests whose
    outcome is a choice (`# Outcomes: any`)."""
    undefined_flags = get_undefined_flags(path)
    rng = random.Random(base_seed)
    for iter_idx, cpu in itertools.product(range(1, iterations + 1), cpus):
        init_regs = generate_random_regs(rng)
        problem = outcome_problem(path, bin_file, qemu_bin, init_regs, cpu, tmp_dir, undefined_flags)
        if problem:
            print(f"{path.name:50} [{Color.RED}FAIL{Color.RESET}]")
            return False, f"Iteration {iter_idx}" + (f" on {cpu}" if cpu else "") + f":\n{problem}"
    print(f"{path.name:50} [{Color.GREEN}PASS{Color.RESET}]")
    return True, ""

def run_alone(seq: str, emu_cmd: List[str]) -> List[str]:
    """The problems of the fuzzer sequence `seq`, whose outcomes include a fault, which would end the batch
    it ran in: it runs alone, as a test whose outcome is a choice (`outcome_problem`), from Kraken's initial
    registers, all zero."""
    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = Path(tmp)
        path = tmp_dir / "src" / "case.S"
        path.parent.mkdir()
        path.write_text(seq + "\n")
        bin_file, compile_err = compile_test_binary(path, tmp_dir)
        if compile_err:
            return [compile_err]
        init_regs = {r: STACK if r == "sp" else 0 for r in REGS}
        problem = outcome_problem(path, bin_file, emu_cmd[0], init_regs, None, tmp_dir, [])
        return [problem] if problem else []

def compare_states(real: ExecutionState, kraken: ExecutionState, undefined_flags: List[str]) -> List[str]:
    """The differences of `real` from `kraken`, outside `kraken`'s UNKNOWN bits (those that differ in `alt`)."""
    alt = ExecutionState(**kraken.alt) if kraken.alt else kraken
    diffs = []
    for r in REGS:
        rv, kv, unknown = real.regs[r], kraken.regs[r], kraken.regs[r] ^ alt.regs[r]
        if (rv ^ kv) & ~unknown:
            diffs.append(f"{r}: QEMU={rv:#x} ({rv}), kraken={kv:#x} ({kv})" +
                         (f", UNKNOWN bits {unknown:#x}" if unknown else ""))

    for f in [f for f in FLAG_MAP if f not in undefined_flags]:
        if real.flags[f] != kraken.flags[f] and kraken.flags[f] == alt.flags[f]:
            diffs.append(f"flag {f}: QEMU={real.flags[f]} | kraken={kraken.flags[f]}")

    differs = lambda i: (real.mem[i] ^ kraken.mem[i]) & ~(kraken.mem[i] ^ alt.mem[i])
    for differ, run in itertools.groupby(range(STACK_SIZE), key=lambda i: bool(differs(i))):
        if differ:
            run = list(run)
            lo, hi = run[0], run[-1] + 1
            diffs.append(f"mem [{STACK - STACK_SIZE + lo:#x}, {STACK - STACK_SIZE + hi:#x}): "
                         f"QEMU={bytes(real.mem[lo:hi]).hex()}, kraken={bytes(kraken.mem[lo:hi]).hex()}")
    return diffs

def test_file_fuzz(path: Path, iterations: int, base_seed: int) -> Tuple[bool, str]:
    qemu_bin = find_tool(["qemu-aarch64", "qemu-aarch64-static"])
    if not qemu_bin:
        return False, "qemu-aarch64 not found."

    with tempfile.TemporaryDirectory() as tmp_dir_str:
        tmp_dir = Path(tmp_dir_str)
        preamble = get_preamble(path)
        cpu = preamble.get("QEMU CPU")
        # QEMU does not run such a test, so it is not assembled.
        if "Kraken rejects" in preamble:
            return test_file_rejected(path, preamble["Kraken rejects"], tmp_dir)
        bin_file, compile_err = compile_test_binary(path, tmp_dir)
        if compile_err:
            print(f"{path.name:50} [{Color.RED}COMPILE ERROR{Color.RESET}]")
            return False, compile_err

        if "Expected fault" in preamble:
            return test_file_fault(path, preamble["Expected fault"], cpu, bin_file, qemu_bin, tmp_dir,
                                   iterations, base_seed)
        if preamble.get("Outcomes") == "any":
            cpus = [c.strip() for c in cpu.split(",")] if cpu else [None]
            return test_file_outcomes(path, cpus, bin_file, qemu_bin, tmp_dir, iterations, base_seed)
        undefined_flags = get_undefined_flags(path)
        rng = random.Random(base_seed)

        start_time = time.time()
        for iter_idx in range(1, iterations + 1):
            init_regs = generate_random_regs(rng)

            real, real_err = run_real_aarch64_qemu(bin_file, qemu_bin, init_regs, cpu)
            kraken, kraken_err = run_kraken_aarch64(path, init_regs, tmp_dir)

            if real_err or kraken_err:
                if iterations == 1:
                    print(f"{path.name:50} [{Color.RED}FAIL{Color.RESET}]")
                else:
                    print(f"\r{path.name:50} [{Color.RED}FAIL at iter {iter_idx}/{iterations}{Color.RESET}]")
                return False, f"Iteration {iter_idx} error:\n" + (real_err or kraken_err)

            diffs = compare_states(real, kraken, undefined_flags)
            if diffs:
                if iterations == 1:
                    print(f"{path.name:50} [{Color.RED}FAIL{Color.RESET}]")
                else:
                    print(f"\r{path.name:50} [{Color.RED}MISMATCH at iter {iter_idx}/{iterations}{Color.RESET}]")
                report = [f"Fuzz failure at iteration {iter_idx}/{iterations}:"]
                report.append("Initial registers:")
                for r in REGS:
                    if r != "sp" and init_regs[r] != 0:
                        report.append(f"  {r}: {init_regs[r]:#x} ({init_regs[r]})")
                report.append("\nDifferences:")
                report.extend(f"  {d}" for d in diffs)
                return False, "\n".join(report)

            if iterations > 1:
                if iter_idx % 10 == 0 or iter_idx == iterations:
                    elapsed = time.time() - start_time
                    rate = iter_idx / elapsed if elapsed > 0 else 0
                    sys.stdout.write(f"\r{path.name:50} [{Color.GREEN}FUZZING {iter_idx}/{iterations}{Color.RESET} ({rate:.1f} iters/s)]")
                    sys.stdout.flush()

        if iterations == 1:
            print(f"{path.name:50} [{Color.GREEN}PASS{Color.RESET}]")
        else:
            print()
        return True, ""

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Kraken AArch64 Test & Fuzz Runner (QEMU vs Lean Semantics)")
    parser.add_argument("target", type=str, help="Target assembly file (.S) or directory containing test files")
    parser.add_argument("--fuzz", type=int, default=1, help="Number of fuzz iterations with random initial registers (default: 1)")
    parser.add_argument("--seed", type=int, default=42, help="Base random seed for fuzzing (default: 42)")

    args = parser.parse_args()

    if not KRAKEN_RUNNER_AARCH64.exists():
        print(f"{Color.RED}Error: Kraken AArch64 runner not found at {KRAKEN_RUNNER_AARCH64}{Color.RESET}")
        print(f"\nTo build it, run the following from the project root:")
        print(f"  {Color.GREEN}lake build krakenrunner_aarch64{Color.RESET}\n")
        sys.exit(1)

    target_path = Path(args.target).resolve()
    files = sorted(target_path.rglob("*.S")) if target_path.is_dir() else ([target_path] if target_path.exists() else [])

    if not files:
        print(f"Error: No .S files found at {target_path}")
        sys.exit(1)

    if args.fuzz > 1:
        print(f"{Color.BOLD}Running AArch64 Tests (Fuzz iterations: {args.fuzz}, Seed: {args.seed}){Color.RESET}\n")

    errors = []
    for idx, f in enumerate(files):
        file_seed = args.seed + idx * 1000
        success, report = test_file_fuzz(f, args.fuzz, file_seed)
        if not success:
            errors.append((f.name, report))

    print(f"\n{Color.BOLD}{'='*60}{Color.RESET}")
    print(f"Result: {len(files) - len(errors)}/{len(files)} passed")
    print(f"{Color.BOLD}{'='*60}{Color.RESET}")

    if errors:
        print(f"\n{Color.RED}Failures:{Color.RESET}")
        for name, report in errors:
            indented = "\n".join(f"    {l}" for l in report.splitlines())
            print(f"\n  {Color.BOLD}{name}{Color.RESET}:\n{indented}")
        sys.exit(1)
    sys.exit(0)
