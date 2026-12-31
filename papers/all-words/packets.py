#!/usr/bin/env python3
"""Small witnesses for the field-rank argument. Run with Python 3.10+."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb

from active import check
from frozen import basis


def rank(rows, p):
    return len(basis(dict(enumerate(rows)), range(len(rows)), p))


def products():
    """Enumerate all 3 x 3 matrices over F3, using r = 2."""
    accepted = 0
    for entries in product(range(3), repeat=9):
        rows = [entries[i:i+3] for i in (0, 3, 6)]
        pairs = [tuple(a*b % 3 for a, b in zip(u, v)) for u, v in combinations(rows, 2)]
        if any(sum(bool(a) for a in row) >= 2 for row in pairs):
            continue
        d = rank(rows, 3)
        high = sum(sum(bool(a) for a in col) >= 2 for col in zip(*rows))
        check(high <= rank(pairs, 3) <= comb(d+1, 2), "sparse products")
        accepted += 1
    print(f"Sparse products: {accepted} grid-free matrices of 19683 over F3.")


def tree(xs, mask=0):
    """Leaf order with the coordinates of the minority-child steps."""
    if len(xs) == 1:
        yield xs[0], mask
        return
    bit = (xs[0] ^ xs[-1]) & -(xs[0] ^ xs[-1])
    a, b = ([x for x in xs if bool(x & bit) == side] for side in (False, True))
    if len(a) < len(b):
        a, b = b, a
    yield from tree(a, mask)
    yield from tree(b, mask | bit)


def test_entry(row, col):
    """Nonzero for inconsistent tuples or complete even words, asymmetric weights."""
    used = value = 0
    for mask, data in row + col:
        if (value ^ data) & used & mask:
            return 2
        value |= data
        used |= mask
    if used == 255 and value.bit_count() % 2 == 0:
        return 1 + (row[0][1].bit_count() & 1)
    return 0


def mixed():
    """Eight one-bit segments. One fixed packet crosses the first boundary."""
    xs = [x for x in range(0, 256, 4) if x.bit_count() % 2 == 0]
    quarters = [3 << (2*i) for i in range(4)]
    maps = quarters[:2] + [(a | b) ^ (a & -a) for a, b in combinations(quarters, 2)]
    stats = Counter()
    for chosen in maps:
        groups, halves = defaultdict(list), {}
        for x in xs:
            # Packet order depends on the word. The crossing packet (3, 0)
            # always goes on the row side, even if its bits are split.
            order = [0, 1] + sorted(range(2, 8), key=lambda j: (x >> j) & 1)
            mask = sum(1 << j for i, j in enumerate(order) if chosen & (1 << i))
            groups[mask, x & mask].append(x)
            sides = [[(3, 0)], []]
            for j in order[2:]:
                bit = 1 << j
                sides[int(not (mask & bit))].append((bit, x & bit))
            halves[x] = [side + [(0, 0)]*(7-len(side)) for side in sides]
        leaves = [(x, m, w) for (m, _), group in groups.items() for x, w in tree(group)]
        for i, (x, a, steps) in enumerate(leaves):
            for j, (y, b, _) in enumerate(leaves):
                entry = test_entry(halves[x][0], halves[y][1])
                fixed, value = a | (255 ^ b), (a & x) | (y & ~b)
                conflict = (x ^ y) & a & ~b
                if entry and not conflict:
                    check(fixed == 255 and value.bit_count() % 2 == 0, "mixed soundness")
                conj = not ((x ^ y) & (a | steps))
                check(i < j or bool(entry and conj) == (i == j), "triangle")
                stats["matrix entries"] += 1
                stats["rank filter"] += int(i > j and conj and not entry and a != b)
                stats["minority"] += int(i > j and a == b and not ((x ^ y) & a))
                stats["crossings"] += int(i == j and (a & 3) == 2)
    check(all(stats[k] for k in ("rank filter", "minority", "crossings")), "coverage")
    print(f'Mixed: {stats["matrix entries"]} entries, {stats["rank filter"]} earlier '
          f'words matching the conjunction excluded by the matrix.')


def guard():
    # Three blocks of two bits. No assignment of at most two bits forces parity.
    trials = 0
    masks = (3, 12, 48)
    for x in range(64):
        for fixed in range(64):
            if fixed.bit_count() > 2:
                continue
            for value in range(64):
                if value & ~fixed:
                    continue
                ws = [w for w in range(64) if w & fixed == value]
                check(any((w ^ x).bit_count() % 2 for w in ws), "forced the guard")
                forced = 0
                for m in masks:
                    forced += all((w ^ x) & m == 0 for w in ws)
                expected = int(fixed in masks and (x & fixed) == value)
                check(forced == expected, "block marks")
                trials += 1
    ranks = []
    for t in range(1, 7):
        order = sorted(range(1 << t), key=int.bit_count)
        for p in (2, 3):
            rows = [[0 if v & ~u else 1 + (u+v) % (p-1) for v in order] for u in order]
            d = rank(rows, p)
            check(d == 1 << t, "subset minor")
            if p == 3:
                ranks.append(d)
    print(f"Guard: {trials} packet checks. Subset ranks over F2 and F3: {ranks}.")


if __name__ == "__main__":
    products()
    mixed()
    guard()
