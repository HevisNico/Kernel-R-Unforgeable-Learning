#!/usr/bin/env python3
"""Check the two simultaneous commands in the repository's event-driven simulator."""
import argparse
import hashlib
from copy import deepcopy
from pathlib import Path
from types import ModuleType

import numpy as np


HERE = Path(__file__).resolve().parent
DEFAULT_CELL = HERE / "cell.py"
if not DEFAULT_CELL.is_file():
    DEFAULT_CELL = (HERE / "../../learning-manufacture/dichotomy/read-at-entry/cell.py").resolve()
SHA256 = "35da8ef3a1edad9df3c539858a4a91c55389337170450755c948ab456ace2e8a"
WORDS = ("AABEACCDB", "AACEABBDC")
LESSONS = dict(A="ac", B="ad", C="bc", D="bd", E="abcd")
PAIRS = {key: (mask, mask) for key, mask in LESSONS.items()}
PAIRS.update(P=("abc", "acd"), Q=("acd", "abc"))
TEST = "PQAPBQCPDQEPQ"
SLOT = 32.0
PORTS = (0, 2)
TOL = 1e-8


def load_cell(path):
    source = path.read_bytes()
    if hashlib.sha256(source).hexdigest() != SHA256:
        raise ValueError(f"{path}: expected SHA-256 {SHA256}")
    module = ModuleType("cell")
    exec(compile(source, str(path), "exec"), module.__dict__)
    return module


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def step(cell, inputs, start):
    """Advance one cell through one slot, keeping every state variable."""
    count = len(cell.fires)
    for time, port in sorted(inputs):
        cell.deliver(port, time)
    cell.run_to(start + SLOT)
    spikes = cell.fires[count:]
    check(len(spikes) <= 1, f"multiple spikes in slot at {start}")
    return spikes[0] - start if spikes else np.nan


def present(triple, mask, start):
    """No stimulus offsets. Both internal edges have transit time one."""
    times, arrivals = [], []
    for cell, lines, target in zip(triple[:2], ("ab", "cd"), PORTS):
        inputs = [(start, p) for line, p in zip(lines, PORTS) if line in mask]
        time = step(cell, inputs, start)
        times.append(time)
        if np.isfinite(time):
            arrivals.append((start + time + 1.0, target))
    times.append(step(triple[2], arrivals, start))
    return times


def snapshot(pair):
    return np.array([[[*cell.z, cell.b] for cell in triple] for triple in pair])


def run(lib, history, initial):
    pair = [[lib.Cell(z=z.copy()) for z in triple] for triple in initial]
    word = WORDS[history]
    for slot, key in enumerate(word):
        for triple in pair:
            present(triple, LESSONS[key], slot * SLOT)

    frozen = snapshot(pair)
    doses = (frozen[:, :, PORTS] - initial[:, :, PORTS]) / 0.6
    expected = [[3, 3], [3, 3], [2, 3] if history == 0 else [3, 2]]
    check(np.max(abs(doses - expected)) < TOL, f"{word}: wrong doses")
    check(np.array_equal(frozen[:, :, 1], initial[:, :, 1]), "inactive port changed")
    check(np.all(frozen[:, :, 3] == lib.B0), "b changed in training")

    trace = []
    for slot, key in enumerate(TEST, start=len(word)):
        times = np.array([present(triple, mask, slot * SLOT)
                          for triple, mask in zip(pair, PAIRS[key])])
        check(np.isfinite(times).all(), f"{word}, slot {slot + 1}: missing spike")
        check(np.array_equal(snapshot(pair), frozen),
              f"{word}, slot {slot + 1}: z or b changed")
        if key in "PQ":
            fast = 0 if key == "P" else 1
            check(times[0, fast] < times[0, 1-fast] and
                  times[1, 1-fast] < times[1, fast], "unexpected relay order")
        trace.append(times)
    energy = min(cell.minE for triple in pair for cell in triple)
    check(energy > 0, "energy gate")
    return np.array(trace), energy


def compare(lib, seed=None):
    initial = np.tile(np.log([0.3, 1.2, 0.3]), (2, 3, 1))
    if seed is not None:
        rng = np.random.default_rng(seed)
        initial[:, :, PORTS] += rng.uniform(-0.003, 0.003, (2, 3, 2))
    # Same two initial triples in both histories. No learning state is injected.
    runs = [run(lib, history, initial) for history in range(2)]
    times = np.array([result[0] for result in runs])  # history, slot, side, cell
    energy = min(result[1] for result in runs)
    ordinary = [i for i, key in enumerate(TEST) if key in LESSONS]
    commands = [i for i, key in enumerate(TEST) if key in "PQ"]
    diff = np.max(abs(times[0, ordinary] - times[1, ordinary]))
    gap = times[:, commands, 0, 2] - times[:, commands, 1, 2]
    # Positive L-R means right wins. Reverse both the command and history signs.
    sign = np.array([1 if TEST[i] == "P" else -1 for i in commands])
    margins = gap * np.array([sign, -sign])
    check(np.min(margins) > 0, f"seed {seed}: wrong winner")
    winners = np.min(times[:, commands, :, 2], axis=2)
    runners_up = np.max(times[:, commands, :, 2], axis=2)
    check(np.all((1.724 < winners) & (winners < 1.737)), "winning time out of bounds")
    check(np.all((1.844 < runners_up) & (runners_up < 1.858)), "later time out of bounds")
    if seed is None:
        check(np.max(abs(winners - 1.73053958)) < 3e-8, "nominal winner time")
        check(np.max(abs(runners_up - 1.85079152)) < 3e-8, "nominal later time")
        check(diff < TOL, "ordinary replay times disagree")
        check(np.ptp(margins) < TOL, "nominal margins disagree")
        print("Nominal times from slot onset. Winner is the first R to fire.")
        print("slot  key    H1 left R    H1 right R  win    H2 left R    H2 right R  win")
        for i in commands:
            row = f"{i + len(WORDS[0]) + 1:4}    {TEST[i]}"
            for left, right in times[:, i, :, 2]:
                winner = "L" if left < right else "R"
                row += f"  {left:11.8f}   {right:11.8f}    {winner}"
            print(row)
        print(f"ABCDE max |H1-H2| over both triples and all cells < {TOL:g}")
        print(f"Minimum winning margin {np.min(margins):.8f}")
        print(f"Minimum sampled energy {energy:.6f}")
    else:
        print(f"{seed:4}  {diff:18.8f}  {np.min(margins):14.8f}  {energy:13.6f}")


def mask_controls(lib):
    """Branch from reached states, keeping even the residual after a silent slot."""
    for history, weak in [(0, 0), (1, 1), (0, None)]:
        word = WORDS[history]
        triple = [lib.Cell(z=np.log([.3, 1.2, .3])) for _ in range(3)]
        for slot, letter in enumerate(word):
            present(triple, LESSONS[letter], slot * SLOT)
        start = len(word) * SLOT
        if weak is None:
            check(np.isnan(present(triple, "a", start)[2]), "weak probe should write")
            start += SLOT
        gains = np.exp(triple[2].z[list(PORTS)])
        expected = [.3*np.exp(.6*(2 if i == weak else 3)) for i in range(2)]
        check(np.max(abs(gains-expected)) < TOL, "starting gains")
        for bits in range(16):
            mask = "".join(c for i, c in enumerate("abcd") if bits & (1 << i))
            active = [bool(bits & 3), bool(bits & 12)]
            writes = weak is not None and sum(active) == 1 and active[weak]
            fork = deepcopy(triple)
            fired = np.isfinite(present(fork, mask, start)).tolist()
            check(fired == active + [any(active) and not writes], "firing pattern")
            diff = snapshot([fork]) - snapshot([triple])
            if writes:
                diff[0, 2, PORTS[weak]] -= 0.6
            check(np.max(abs(diff)) < TOL, "unexpected update")
    print("Mask controls: 16 masks from each of (W,H), (H,W), (H,H) passed.")


def fresh_reader(lib):
    """Proposition 7. Only the output firing bit can affect the decision.

    Start every call on the left. The network evolves continuously through
    three calls, including the silent slot where the first write occurs.
    """
    for history, word in enumerate(WORDS):
        pair = [[lib.Cell(z=np.log([.3, 1.2, .3])) for _ in range(3)] for _ in range(2)]
        for slot, letter in enumerate(word):
            for triple in pair:
                present(triple, LESSONS[letter], slot * SLOT)
        start = len(word) * SLOT
        answers, writes = [], []
        for _ in range(3):
            before = snapshot(pair)
            answer = 1
            for side in range(2):
                fired = []
                for j, triple in enumerate(pair):
                    mask = "a" if j == side else ""
                    fired.append(bool(np.isfinite(present(triple, mask, start)[2])))
                start += SLOT
                if not fired[side]:
                    answer = 0
                    break
            answers.append(answer)
            # Inspect parameters for verification only, after the answer.
            diff = snapshot(pair) - before
            expected = np.zeros_like(diff)
            if history == 0 and len(answers) <= 2:
                expected[len(answers) - 1, 2, PORTS[0]] = 0.6
            check(np.max(abs(diff - expected)) < TOL, "unexpected fresh-reader update")
            writes.append(round(diff.sum() / 0.6))
        check(answers == ([0, 0, 1] if history == 0 else [1, 1, 1]), "reader answers")
        trace = " ".join(f"H{i+1}" for i in answers)
        print(f"Fresh reader after H{history+1}: {trace} | writes {writes}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cell", type=Path, default=DEFAULT_CELL)
    parser.add_argument("--nominal-only", action="store_true", help="skip four perturbed runs")
    args = parser.parse_args()
    lib = load_cell(args.cell)
    print(f"cell.py SHA-256 {SHA256}")
    print(f"H1 {WORDS[0]}    H2 {WORDS[1]}    test {TEST}    slot {SLOT:g}")
    print("A ac    B ad    C bc    D bd    E abcd    P (abc,acd)    Q (acd,abc)")
    compare(lib)
    if not args.nominal_only:
        print("\nIndependent initial log-gain offsets in [-0.003,0.003] on 12 used ports.")
        print("Each seed uses the same offsets in H1 and H2.")
        print("seed    ABCDE max |H1-H2|      min margin  min sampled E")
        for seed in range(4):
            compare(lib, seed)
    print("Every test slot: one spike per cell, z and b unchanged at slot end.")
    print("Every P and Q: opposite winners across histories, reversed by command.")
    mask_controls(lib)
    fresh_reader(lib)


if __name__ == "__main__":
    main()
