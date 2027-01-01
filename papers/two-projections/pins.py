#!/usr/bin/env python3
"""Check six pinned variables per split master bit. Run with python3 -B pins.py.

Python 3.10+, standard library. Each cell is a 60-bit mask. We check the
master labels, four copies, three shifted tie partitions and endpoint
equalities. All other cells and controls stay fixed and are omitted.
The product disks themselves are tested separately in disks.py.
"""

from itertools import permutations, product


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def even(p):
    return sum(a > b for i, a in enumerate(p) for b in p[i+1:]) % 2 == 0


G = [p for p in permutations(range(5)) if even(p)]
index = {p: i for i, p in enumerate(G)}
mul = [[index[tuple(x[j] for j in y)] for y in G] for x in G]
inv = [index[tuple(p.index(j) for j in range(5))] for p in G]
one, cycle = index[tuple(range(5))], index[(0, 1, 3, 4, 2)]
full = (1 << len(G)) - 1
bits = tuple(product((0, 1), repeat=2))


def check_equalities():
    # For uPQ = e, the value of Q is forced. Check every possible second
    # endpoint v. The same test applies to all four rows sharing D,F in a tie.
    check(len(G) == 60, "wrong group")
    for u, p in product(range(60), repeat=2):
        q = inv[mul[u][p]]
        possible = [v for v in range(60) if mul[mul[v][p]][q] == one]
        check(possible == [u], "endpoint equality or tie")


def ties(n):
    blocks = []
    for shift in range(3):
        groups = [tuple((i+shift+j) % n for j in range(4)) for i in range(0, n, 4)]
        check(sorted(i for g in groups for i in g) == list(range(n)), "partition")
        blocks.extend((shift+1, group) for group in groups)
    seen = {0}
    while True:
        more = seen.union(*(g for _, g in blocks if seen.intersection(g)))
        if more == seen:
            break
        seen = more
    check(len(seen) == n, "disconnected ties")
    return blocks


def split(rows, blocks, left, right):
    # rows[i] is the original occurrence of physical variable i.
    # Row 0 faces the left endpoint, row 1 the right, row 2 the inverse.
    cells = []
    readings = [one] * len(rows)
    for side in range(3):
        pins = ({len(rows)-1} if side < 2 else {i for i, row in enumerate(rows) if row == 0})
        line = one if side < 2 else left
        base = one if side < 2 else right
        # Connected ties force the value of the pinned tie incidences on
        # every free variable. A pinned variable can differ in its line cell.
        labels = []
        for i in range(len(rows)):
            masks = (1 << line,) + (1 << base,)*3 if i in pins else (full,)*4
            cells.extend(masks)
            labels.append((line if i in pins else base, base, base, base))
            for mask, label in zip(masks, labels[-1]):
                remainder = mask ^ (1 << label)
                expected = 0 if i in pins else full ^ (1 << base)
                check(remainder == expected, "non-disjoint cover or missing ports")
            readings[i] = mul[readings[i]][labels[-1][0]]
        for slot, group in blocks:
            # D=e, F=base inverse, with the tie incidence indexed by shift.
            check(all(mul[labels[i][slot]][inv[base]] == one for i in group),
                  "tie extension")
        check(mul[base][inv[base]] == one, "inverse row")
    check(all(u == (left if row == 0 else right) for u, row in zip(readings, rows)),
          "wrong endpoint or background value")
    check(sum(mask != full for mask in cells) == 6*4, "pin count")
    return tuple(cells)


def distance(x, y):
    return sum((u ^ v).bit_count() for u, v in zip(x, y, strict=True))


def example(rows):
    blocks = ties(len(rows))
    masters = {(a, b): split(rows, blocks, (one, cycle)[a], (one, cycle)[b])
               for a, b in bits}
    # The binary code is x and the ternary code for y is (0,y).
    data = {(x, y): masters[x, 0] + masters[0, 0] + masters[y, 0] for x, y in bits}
    zero = data[0, 0]
    free = (full,) * len(zero)
    # One edge of each type, in the same order in both projections.
    wide = {i: data[i] + zero + free for i in bits}
    thin = {i: data[i] + free + zero for i in bits}
    loss = 3*6*4*59
    check(loss == 4248, "weight formula")
    for i in bits:
        check(distance(wide[i], thin[i]) == 2*loss, "changed constants")
        for word in (wide[i], thin[i]):
            check(sum(60-mask.bit_count() for mask in word) == 2*loss, "weight")
        for j in bits:
            expected = 8*sum(a != b for a, b in zip(i, j))
            check(distance(wide[i], wide[j]) == distance(thin[i], thin[j]) == expected,
                  "input distance")
    for columns in zip(*(wide[i] for i in bits), *(thin[i] for i in bits)):
        if len(set(columns[:4])) > 1 or len(set(columns[4:])) > 1:
            check(columns[:4] == columns[4:], "different literal positions or signs")


if __name__ == "__main__":
    check_equalities()
    for degree in (3, 4, 7):
        example([i // 4 for i in range(4*degree)])
        example([i % degree for i in range(4*degree)])
    print("A5 equalities checked for 216000 triples. Connected ties at degrees 3, 4, 7.")
    print("Two copy orders, four endpoint pairs, six pinned variables per master bit.")
    print("Each split edge loses 4248 ones. Identical literals, eight changed ports per input bit.")
