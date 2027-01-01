#!/usr/bin/env python3
"""Finite packing optima and two-child guarded entries. Python 3.10+."""

from functools import lru_cache
from itertools import product

from active import check
from churn import parity


def ceiling(x, y):
    return (x+y-1)//y


def predicted(r, q, b):
    if b <= r:
        return ceiling(r*q, b)
    path = 1 + ceiling(r, b-r)
    return q - q//path


@lru_cache(None)
def optimum(remaining, b):
    """Cover by pieces meeting at most two classes with no catalogue cap."""
    if not remaining:
        return 0
    # Some entry touches the first class. Try each second class and split.
    head, *rest = remaining
    best = sum(remaining)
    for take in range(1, min(head, b)+1):
        for other in {0, *rest}:
            new = rest.copy()
            if other:
                new.remove(other)
            # Extra positions from that same second class never cost more.
            new.extend((head-take, max(0, other-(b-take))))
            state = tuple(sorted((s for s in new if s), reverse=True))
            best = min(best, 1 + optimum(state, b))
    return best


def tilings():
    trials = corrections = 0
    for r in range(2, 8):
        for b in range(2, 2*r+1):
            for q in range(1, 8):
                size = optimum((r,)*q, b)
                check(size == predicted(r, q, b), "packing formula")
                corrections += int(size > ceiling(r*q, b))
                trials += 1
        optimum.cache_clear()
    check(corrections and predicted(3, 3, 5) == 2, "path correction")
    print(f"Packing: {trials} optima, {corrections} above the volume bound.")


def entries():
    # Four bits, two physical readings per bit with opposite signs.
    layout = [range(i, i+2) for i in range(0, 8, 2)]
    # An entry with 2+1 data and a singleton. Positions 6,7 can also use raw wires.
    catalogue = []
    for left, right in [((0, 1), (2,)), ((3,), ())]:
        for bits in product((0, 1), repeat=len(left)+len(right)):
            assignment = dict(zip(left+right, bits))
            sides = [{i: assignment[j] ^ (i % 2) for j in piece for i in layout[j]}
                     for piece in (left, right)]
            catalogue.append(sides)
    n = inconsistent = 0
    matched = [0, 0]
    for raw in product((0, 1), repeat=8):
        actual = sum(any(raw[i] ^ (i % 2) for i in side) for side in layout) % 2
        coherent = all(raw[i] != raw[i+1] for i in range(0, 8, 2))
        for mode in (0, 1):
            guard = actual == mode
            live, exact = [], []
            for left, right in catalogue:
                first, second = (all(raw[i] == v for i, v in side.items())
                                 for side in (left, right))
                if (first or guard) and (second or guard):
                    live.append(left | right)
                if first and second:
                    exact.append(left | right)
            check(not guard or len(live) == len(catalogue), "candidate pool")
            decoded = {}
            for i, sign in product(range(8), range(2)):
                bit = raw[i] ^ sign
                match = any(i in a and a[i] ^ sign == mode for a in live)
                decoded[i, sign] = mode if match else bit
            check(parity(decoded, layout) == actual, "physical decoder")
            if coherent and guard:
                check(len(exact) == 2, "selected entries")
                for i in range(8):
                    check(any(a.get(i) == raw[i] for a in exact), "true minterm")
                matched[mode] += 1
            n += 1
            inconsistent += int(not coherent)
    check(all(matched), "both displays")
    print(f"Decoder: {n} words with mode, {inconsistent} inconsistent, matches {matched}.")


if __name__ == "__main__":
    tilings()
    entries()
