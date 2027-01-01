#!/usr/bin/env python3
"""Finite rank and donor experiments for the grouping note. Python 3.10+."""

from collections import Counter
from fractions import Fraction
from itertools import product

from active import check, subsets
from packets import rank
from pivots import pairings


def donor():
    # A name contains two positions. A grouping can use it exactly when
    # those positions are paired. Choose either of the first two pairs.
    rows = list(pairings(tuple(range(6))))
    counts = Counter(pair for row in rows for pair in row[:2])
    pass_count = Counter(pair for row in rows for pair in row)
    n = len(rows)
    check(n == 15 and set(pass_count.values()) == {3}, "fixed donor density")
    b = sum(Fraction(c, 2*n)*Fraction(pass_count[k], n) for k, c in counts.items())
    check(b == Fraction(1, 5), "exchange")
    # Two independent requests, one shared four-valued observation.
    options = list(pass_count)
    decoders = [(options[i], options[5+i]) for i in range(4)]
    success = sum(any(a in x and c in y for a, c in decoders) for x, y in product(rows, repeat=2))
    check(Fraction(success, n*n) <= len(decoders)*b*b, "joint upper bound")
    print(f"Exchange: {n} groupings, pass rate {b}, joint success {success}/{n*n}.")


def supports():
    q = 4
    masks = sorted(range(1 << q), key=int.bit_count)
    layouts = list(pairings(tuple(range(q))))
    z = [(u, v) for u, v in product(range(3), repeat=2) if u <= v]
    full = set(masks)
    tests = cells = 0
    for fixed in (False, True):
        available = {}
        for u, v in z:
            parts = layouts[(u+v) % 3]
            unions = {sum(1 << j for piece in sub for j in piece) for sub in subsets(parts)}
            available[u, v] = full if fixed else unions
        multiplicity = 16 if fixed else 4
        check(all(len(x) == multiplicity for x in available.values()), "mask multiplicity")
        for prime in (2, 3):
            for weighted in (False, True):
                def entry(s, u, t, v):
                    allowed = available.get((u, v), ())
                    if t & ~s or s not in allowed or t not in allowed:
                        return 0
                    return 1 + (s*v + t*u + s*t) % (prime-1) if weighted else 1

                matrix = [[entry(s, u, t, v) for t in masks for v in range(3)]
                          for s in masks for u in range(3)]
                block_sum = sum(rank([[entry(s, u, s, v) for v in range(3)]
                                      for u in range(3)], prime) for s in masks)
                d = rank(matrix, prime)
                check(d >= block_sum >= 3*multiplicity, "triangular product")
                if fixed:
                    check(d == 48, "singleton product")
                tests += 1
                cells += len(matrix)**2
    print(f"Questions: {tests} matrices, {cells} entries, both fields.")


if __name__ == "__main__":
    donor()
    supports()
