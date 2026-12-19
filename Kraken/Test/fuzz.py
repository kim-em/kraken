"""Common batched differential fuzzer harness shared between x86_64 and AArch64."""

import argparse
import json
import subprocess
import tempfile
import time
from collections import Counter
from pathlib import Path


def kraken(runner, *args, inp=None):
    res = subprocess.run([runner, *map(str, args)], input=inp, stdout=subprocess.PIPE, check=True)
    return json.loads(res.stdout)


def hardware_asm(asm_tests, seqs):
    """One binary that runs every sequence from Kraken's initial state and writes each final state
    to stdout, in the layout `parse_raw_state` reads. Each `save_state` runs before the next
    sequence's `reset_state`, so it can snapshot memory that the reset overwrites."""
    state_bytes = asm_tests.STATE_BYTES
    blocks = [
        asm_tests.batch_case(seq, f"_final_states + {i * state_bytes}", i)
        for i, seq in enumerate(seqs)
    ]
    total = state_bytes * len(seqs)
    return f"""
.bss
.balign 8
_final_states: .space {total}
{asm_tests.STACK_SECTION}
.text
.globl _start
_start:
{"".join(blocks)}
{asm_tests.write_and_exit("_final_states", total)}"""


def run_hardware(asm_tests, seqs, as_cmd, ld_cmd, emu_cmd=()):
    state_bytes = asm_tests.STATE_BYTES
    with tempfile.TemporaryDirectory() as tmp:
        src, obj, exe = (Path(tmp) / f"batch.{ext}" for ext in ("S", "o", "bin"))
        src.write_text(hardware_asm(asm_tests, seqs))
        subprocess.run([*as_cmd, "-o", obj, src], check=True)
        subprocess.run([*ld_cmd, asm_tests.LD_STACK, "-o", exe, obj], check=True)
        raw = subprocess.run([*emu_cmd, exe], check=True, capture_output=True, timeout=30).stdout
    return [asm_tests.parse_raw_state(raw[i * state_bytes:(i + 1) * state_bytes]) for i in range(len(seqs))]


def allowed_diffs(asm_tests, hw, prediction):
    """No differences when the hardware's final state is one of the states Kraken allows (`states`);
    otherwise the differences from each of them."""
    diffs = [asm_tests.compare_states(hw, asm_tests.ExecutionState(**s), []) for s in prediction["states"]]
    if any(not d for d in diffs):
        return []
    if len(diffs) == 1:
        return diffs[0]
    return [line for i, d in enumerate(diffs, 1) for line in [f"against Kraken's state {i}:", *d]]


def non_negative(s):
    n = int(s)
    if n < 0:
        raise argparse.ArgumentTypeError(f"{s} is negative")
    return n


def run_fuzzer(asm_tests, as_cmd, ld_cmd, emu_cmd=(), description=None, choices=0):
    p = argparse.ArgumentParser(description=description)
    p.add_argument("--seed", type=non_negative, default=42)
    p.add_argument("--batches", type=non_negative, default=5)
    p.add_argument("--batch-size", type=non_negative, default=100)
    p.add_argument("--length", type=non_negative, default=12)
    p.add_argument("--only", default="",
                   help="comma-separated mnemonic prefixes to restrict the instruction pool to, e.g. sha256,pshuf")
    p.add_argument("--choices", type=non_negative, default=choices,
                   help="sequences per batch whose outcome is a choice, run whole (default %(default)s)")
    args = p.parse_args()
    only = [s.strip() for s in args.only.split(",") if s.strip()]

    per_mnemonic = Counter()
    failures = total = labelled = 0
    start = time.perf_counter()
    for b in range(args.batches):
        seed = args.seed + b
        request = {"seed": seed, "count": args.batch_size, "length": args.length, "only": only,
                   "choices": args.choices}
        generated = kraken(asm_tests.KRAKEN_RUNNER, "--generate", inp=json.dumps(request).encode())
        pool = generated["pool"]
        unmatched = [prefix for prefix in only if not any(m.startswith(prefix) for m in pool)]
        if unmatched:
            print(f"seed {seed}: no assemblable instruction has a mnemonic starting with {', '.join(unmatched)}")
            return 2
        if b == 0:
            print(f"pool: {len(pool)} mnemonics" + (f" matching {args.only}" if args.only else ""))
        seqs = generated["seqs"]
        per_mnemonic.update({m: 0 for m in pool})
        per_mnemonic.update(generated["runs"])
        # The sentinel at each end of the batch checks the harness itself.
        sentinel = asm_tests.BATCH_SENTINEL
        cases = [sentinel, *seqs, sentinel]
        preds = kraken(asm_tests.KRAKEN_RUNNER, "--batch", inp=json.dumps(cases).encode())
        for k in (preds[0], preds[-1]):
            if not k["ok"]:
                raise RuntimeError(f"Kraken cannot run the sentinel `{sentinel}`: {k['error']}")
        # A sequence Kraken cannot predict is a failure, reported before the hardware runs, and stays out of
        # the batch, which it might end, as would one that may end in a fault: that one runs alone
        # (`asm_tests.run_alone`).
        for i, (seq, k) in enumerate(zip(seqs, preds[1:-1], strict=True)):
            if not k["ok"]:
                failures += 1
                print(f"\n[FAIL] seed={seed} seq={i}:\n{seq}\nKraken: {k['error']}")
        in_batch = [k["ok"] and not k["faults"] for k in preds]
        batched = iter(run_hardware(asm_tests, [c for c, b in zip(cases, in_batch) if b], as_cmd, ld_cmd, emu_cmd))
        hw_states = [next(batched) if b else None for b in in_batch]
        for hw, k in ((hw_states.pop(0), preds.pop(0)), (hw_states.pop(), preds.pop())):
            if diffs := allowed_diffs(asm_tests, hw, k):
                raise RuntimeError(f"the hardware harness is broken: `{sentinel}` differs from Kraken\n" + "\n".join(diffs))
        for i, (seq, hw, k) in enumerate(zip(seqs, hw_states, preds, strict=True)):
            if not k["ok"]:
                continue
            diffs = asm_tests.run_alone(seq, emu_cmd) if hw is None else allowed_diffs(asm_tests, hw, k)
            if diffs:
                failures += 1
                print(f"\n[FAIL] seed={seed} seq={i}:\n{seq}\n" + "\n".join(diffs))
        # The first pair after the pool's sequences is generated to match exactly, so it must reach a
        # labelled choice: the batch exercises the pairs' matching attempts.
        if args.choices and not (preds[args.batch_size]["ok"] and preds[args.batch_size]["labelled"]):
            failures += 1
            print(f"\n[FAIL] seed={seed} seq={args.batch_size}: no labelled choice:\n{seqs[args.batch_size]}")
        total += len(seqs)
        labelled += sum(k["ok"] and k["labelled"] for k in preds)
        print(f"batch {b + 1}/{args.batches}: {total} seqs, {total / (time.perf_counter() - start):.0f} seq/s, {failures} failures")
    never = sorted(m for m, n in per_mnemonic.items() if n == 0)
    least = [(m, n) for m, n in per_mnemonic.most_common()[::-1] if n][:5]
    if never:
        print("never accepted into a sequence (jumps, or every form faults): " + ", ".join(never))
    if args.choices:
        print(f"sequences that reached a labelled choice: {labelled}")
    print("least run: " + ", ".join(f"{m} ({n})" for m, n in least))
    return 1 if failures else 0
