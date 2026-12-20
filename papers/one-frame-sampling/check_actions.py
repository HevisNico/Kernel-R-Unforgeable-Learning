#!/usr/bin/env python3
"""Exact checks for the companion note on state and action."""

from collections import Counter
from itertools import product


def check(ok, where):
    if not ok:
        raise ArithmeticError(where)


def trajectories():
    """Identical passive laws under fair commands, different responses."""
    def path_for(x, word, parity):
        path = [x]
        for u in word:
            x = x ^ u if parity else u
            path.append(x)
        return tuple(path)

    words = list(product((0, 1), repeat=9))
    counts = [Counter(path_for(x, word, parity) for x in (0, 1) for word in words)
              for parity in (False, True)]
    check(counts[0] == counts[1] and max(counts[1].values()) == 1, "passive laws")
    for word in words:
        for parity in (False, True):
            a, b = [path_for(x, word, parity) for x in (0, 1)]
            check(all((p != q) == parity for p, q in zip(a[1:], b[1:])),
                  "common command test")
    print(f"Equally likely paths per rule: {len(counts[0])}.")


def supports():
    """Compare two tests for a closed binary register on three states."""
    sectors = []
    for z in product((-1, 0, 1), repeat=3):
        if 0 not in z or 1 not in z:
            continue
        masks = tuple(sum(1 << x for x in range(3) if z[x] == i) for i in [0, 1])
        sectors.append([(u*3+x, 7 ^ masks[z[x] ^ u])
                         for x in range(3) if z[x] >= 0 for u in range(2)])
    hist = Counter()
    for P in product(range(1, 8), repeat=6):
        direct = any(all(not (P[j] & forbidden) for j, forbidden in S) for S in sectors)
        # The lifted chain uses x for label zero and 3+x for label one.
        reach = [(1 << x) | P[x] | (P[3+x] << 3) for x in range(3)]
        reach += [(1 << (3+x)) | (P[x] << 3) | P[3+x] for x in range(3)]
        for k in range(6):
            bk, targets = 1 << k, reach[k]
            for i in range(6):
                if reach[i] & bk:
                    reach[i] |= targets
        exact = False
        for C in set(reach):
            if any(reach[i] != C for i in range(6) if (C >> i) & 1):
                continue  # not a bottom component
            lo, hi = C & 7, C >> 3
            check(lo and hi, "both labels required")
            check((lo & hi) == 0 or lo == hi, "constant fibre size")
            exact |= not (lo & hi)
        check(direct == exact, ("direct and recurrent tests", P))
        hist[direct] += 1
    check(sum(hist.values()) == 7**6, "exhaustive enumeration")
    print(f"Supports: {sum(hist.values())}. Exact sectors: {hist[True]}.")


if __name__ == "__main__":
    trajectories()
    supports()
