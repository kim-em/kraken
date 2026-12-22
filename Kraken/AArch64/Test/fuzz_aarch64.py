#!/usr/bin/env python3
"""Batched differential fuzzer: runs random AArch64 sequences that Kraken deems deterministic
(krakenrunner_aarch64 --generate) on QEMU and compares with Kraken's prediction (--batch). Each batch
also has load-exclusive/store-exclusive pairs, whose outcome is a choice: QEMU's final state must be
one of the states Kraken allows. First it checks the registers Kraken takes each instruction to read
(krakenrunner_aarch64 --check-reads), on which those states rely, against Kraken's semantics, and that
--batch reports a labelled choice that leaves a single final state (`LABELLED_ONE_STATE`)."""

import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Test"))
import asm_tests
from fuzz import kraken, run_fuzzer

# A store-exclusive that matches its load-exclusive and stores the bytes it loaded, with the status
# discarded: it reaches a labelled choice, whose two outcomes leave the same state.
LABELLED_ONE_STATE = "sub x1, sp, #16\nldxr x2, [x1]\nstxr wzr, x2, [x1]"


def main():
    as_cmd = asm_tests.get_assembler()
    ld_cmd = asm_tests.get_linker()
    qemu_bin = asm_tests.find_tool(["qemu-aarch64", "qemu-aarch64-static"])
    if not as_cmd or not ld_cmd or not qemu_bin:
        raise RuntimeError("Missing AArch64 assembler, linker, or qemu-aarch64.")
    subprocess.run([asm_tests.KRAKEN_RUNNER_AARCH64, "--check-reads", "0", "20000"], check=True)
    [pred] = kraken(asm_tests.KRAKEN_RUNNER_AARCH64, "--batch", inp=json.dumps([LABELLED_ONE_STATE]).encode())
    if not (pred["ok"] and len(pred["states"]) == 1 and pred["labelled"]):
        raise RuntimeError(f"--batch does not report the labelled choice of `{LABELLED_ONE_STATE}`: {pred}")
    return run_fuzzer(asm_tests, as_cmd=as_cmd, ld_cmd=ld_cmd, emu_cmd=[qemu_bin, "-cpu", asm_tests.QEMU_CPU], description=__doc__,
                      choices=10)


if __name__ == "__main__":
    sys.exit(main())
