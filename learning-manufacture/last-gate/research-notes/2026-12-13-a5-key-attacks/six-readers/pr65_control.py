"""Finite witness counts for the six published synthetic experiments of PR 65.

No key, witness or unknown external input is requested. The cases, sizes and
sample seeds below are fixed by the public experiment. Uses NumPy.
"""
import hashlib
import importlib.util
from itertools import combinations
from pathlib import Path
import sys
import time

import numpy as np


def plan(rows, initial):
    known = set(initial)
    left = set(range(len(rows)))
    steps = []
    while left:
        j = min(left, key=lambda j: (len(set(rows[j]) - known), j))
        new = set(rows[j]) - known
        if len(new) > 1:
            break
        known.update(new)
        steps.append((j, next(iter(new), None)))
        left.remove(j)
    return steps


def schedules(n, rows):
    for k in (1, 2, 3):
        wins = []
        for start in combinations(range(n), k):
            steps = plan(rows, start)
            if len(steps) == len(rows):
                wins.append((start, steps))
        if wins:
            return wins
    raise AssertionError("unexpected fixture")


def count(n, rows, y, mul, inv, schedule):
    # All assignments of the small determining set, each represented once.
    # This function gets only the public equations, the schedule and group tables.
    seed, steps = schedule
    order = len(inv)
    assert n in (6, 9, 12) and len(seed) <= 3 and order in (6, 60)
    values = np.indices((order,) * len(seed), dtype=np.int16).reshape(len(seed), -1)
    z = [None] * n
    for i, arr in zip(seed, values, strict=True):
        z[i] = arr
    alive = np.ones(order**len(seed), dtype=bool)
    for j, d in steps:
        a, b, c = rows[j]
        if d == a:
            z[a] = mul[y[j], inv[mul[z[b], z[c]]]]
        elif d == b:
            z[b] = mul[mul[inv[z[a]], y[j]], inv[z[c]]]
        elif d == c:
            z[c] = mul[inv[mul[z[a], z[b]]], y[j]]
        else:
            assert d is None
            alive &= (mul[mul[z[a], z[b]], z[c]] == y[j])
    assert all(v is not None for v in z)
    return int(np.count_nonzero(alive))


def pinned(path):
    digest = "21807d9f08ce65fac1b4bc27e572c441c7e78c8dc4eb9bad237d15f1f1057f59"
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise RuntimeError("expected keylib.py from the pinned PR 65 revision")
    spec = importlib.util.spec_from_file_location("pr65_reference", path)
    ref = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ref)
    return ref


def run(path, timings=False):
    ref = pinned(path)
    print("q   n  sample   shared_pairs   start_size   start_sets   assignments   solutions")
    for q in (4, 2):
        group = ref.Group(q)
        mul = np.array(group.MUL, dtype=np.int16)
        inv = np.array(group.INV, dtype=np.int16)
        for n in (6, 9, 12):
            for seed in (n*1000, n*1000+1):
                rows, hidden, y = ref.keygen(group, n, 4, seed, linear=n >= 12)
                assert len(rows) == 4*n//3
                assert all(sum(i in row for row in rows) == 4 for i in range(n))
                assert ref.check(group, rows, y, hidden)
                pairs = len(ref.shared_pairs(rows))
                start = time.perf_counter()
                plans = schedules(n, rows)
                schedule = min(plans, key=lambda sp: tuple(d is not None for _, d in sp[1]))
                k = len(schedule[0])
                solutions = count(n, rows, y, mul, inv, schedule)
                elapsed = time.perf_counter() - start
                assert solutions >= 1
                line = (f"{q} {n:3} {seed:7} {pairs:14} {k:12} {len(plans):12}"
                        f" {len(inv)**k:13} {solutions:11}")
                print(line + (f" {elapsed*1000:.2f} ms" if timings else ""))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run(Path(sys.argv[1]), "--time" in sys.argv)
