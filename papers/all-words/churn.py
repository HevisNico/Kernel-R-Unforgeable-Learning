#!/usr/bin/env python3
"""Finite checks for guarded entries and changes of signed records.

Run with Python 3.10+ and the standard library. The guard tests include
inconsistent physical copies. The noise tests average over every word
and every flip mask, with exact rational probabilities.
"""

from collections import Counter
from fractions import Fraction
from itertools import product


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def blocks(widths):
    start = 0
    for k in widths:
        yield range(start, start+k)
        start += k


def display(word, copies):
    return tuple(bit ^ (j % 2) for bit in word for j in range(copies))


def parity(literal, groups):
    """Negations only at the leaves. Take parity of the group disjunctions."""
    odd, even = 0, 1
    for group in groups:
        yes = max(literal[i, i % 2] for i in group)
        no = min(literal[i, 1 - i % 2] for i in group)
        odd, even = (odd & no) | (even & yes), (odd & yes) | (even & no)
    return odd


def check_guard():
    stats = Counter()
    for widths, copies in [((2, 1), 2), ((1,), 8)]:
        groups = list(blocks([copies] * sum(widths)))
        layout = list(blocks([copies*k for k in widths]))
        for raw in product((0, 1), repeat=copies*sum(widths)):
            actual = sum(any(raw[i] ^ (i % 2) for i in g) for g in groups) % 2
            for mode in (0, 1):
                guard = int(actual == mode)
                decoded, selected = {}, {}
                coherent = True
                for k, block in zip(widths, layout):
                    words = [display(w, copies) for w in product((0, 1), repeat=k)]
                    match = [int(w == raw[block.start:block.stop]) for w in words]
                    valid = max(match)
                    coherent &= bool(valid)
                    entries = [m | guard for m in match]
                    if guard:
                        check(all(entries), "nonconstant guarded pool")
                    for j, i in enumerate(block):
                        for sign in (0, 1):
                            bit = raw[i] ^ sign
                            ids = [t for t, w in enumerate(words) if w[j] ^ sign == mode]
                            if mode:
                                value = max(entries[t] for t in ids) | ((1-valid) & bit)
                            else:
                                value = min(1-entries[t] for t in ids) & (valid | bit)
                            decoded[i, sign] = value
                            check(value == (mode if guard else bit), "signed decoder")
                            # Leave only the matching minterm and omit the fallback.
                            hit = max(match[t] for t in ids)
                            selected[i, sign] = hit if mode else 1-hit
                check(parity(decoded, groups) == actual, "guard changed output")
                if coherent and guard:
                    check(parity(selected, groups) == mode, "matching entries alone")
                    stats[mode] += 1
                stats["inconsistent"] += int(not coherent)
                stats["words"] += 1
    check(stats[0] and stats[1] and stats["inconsistent"], "guard coverage")
    print(f'Guard checks {stats["words"]}, inconsistent displays {stats["inconsistent"]}, '
          f'matched zeros {stats[0]}, matched ones {stats[1]}.')


def record(x, layout, fixed):
    """Each gate name is paired with its actual value."""
    names = {((j, (x >> b.start) % (1 << len(b))), 1) for j, b in enumerate(layout)}
    return names | {((i, None), (x >> i) & 1) for i in fixed}


def check_noise():
    # Each layout partitions the cube into naming blocks and individual readouts.
    cases = [((2, 3), 0), ((), 4), ((1, 2), 2), ((3, 2), 1), ((2,), 4)]
    rates = [Fraction(a, b) for a, b in [(0, 1), (1, 7), (1, 3), (1, 2)]]
    pairs = 0
    for widths, count in cases:
        n = sum(widths) + count
        layout, fixed = list(blocks(widths)), range(sum(widths), n)
        records = [record(x, layout, fixed) for x in range(1 << n)]
        totals = Counter()
        for mask in range(1 << n):
            touched = sum(any(mask & (1 << i) for i in b) for b in layout)
            changed = sum((mask >> i) & 1 for i in fixed)
            for x, before in enumerate(records):
                distance = len(before ^ records[x ^ mask])
                check(distance == 2*(touched+changed), "signed symmetric difference")
                totals[mask.bit_count()] += distance
                pairs += 1
        for p in rates:
            mean = sum(d*p**h*(1-p)**(n-h) for h, d in totals.items()) / (1 << n)
            expected = 2*(count*p + sum(1-(1-p)**k for k in widths))
            check(mean == expected, "noise expectation")
    print(f'Signed records {pairs} ordered pairs, {len(cases)*len(rates)} exact means.')


if __name__ == "__main__":
    check_guard()
    check_noise()
