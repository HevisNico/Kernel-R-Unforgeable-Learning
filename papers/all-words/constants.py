#!/usr/bin/env python3
"""Check the constant packets under deletions and separate occurrence pins.

Run with Python 3.10+ and the standard library. The enumeration is symbolic.
A difference mask records the free names that change between two solutions
to the same pinned system. All lines incident to such names must be active.
A name outside the mask has the same value in the two solutions at any
given occurrence. It can still have different values on different lines.
"""

from collections import Counter
from itertools import combinations, permutations, product


def check(ok, detail):
    if not ok:
        raise AssertionError(detail)


def even(p):
    return sum(a > b for i, a in enumerate(p) for b in p[i+1:]) % 2 == 0


perms = [g for g in permutations(range(5)) if even(g)]
index = {p: i for i, p in enumerate(perms)}
G = range(len(perms))
one = index[tuple(range(5))]
mul = [[index[tuple(x[i] for i in y)] for y in perms] for x in perms]
inv = [index[tuple(p.index(i) for i in range(5))] for p in perms]


def cycle(a, b, c):
    p = list(range(5))
    p[a], p[b], p[c] = b, c, a
    return index[tuple(p)]


def triple(x, y, z):
    return mul[mul[x][y]][z]


cycles = (cycle(0, 1, 2), cycle(2, 3, 4), cycle(0, 1, 3))
groups = [(one, g, inv[g]) for g in cycles]
X, T = tuple(range(4)), tuple(range(4, 8))
tetra = list(combinations(X, 3))
rows = tetra + list(combinations(T, 3)) + [(2, 4, 5), (6, 7, 3)]


def check_full():
    # The first two tetrahedron lines force both trailing entries.
    candidates = []
    for u, v in product(G, repeat=2):
        t = inv[mul[u][v]]
        check(triple(u, v, t) == triple(v, t, u) == triple(t, u, v) == one,
              "cyclic rotation")
        a = (u, v, t, t)
        if all(triple(*(a[i] for i in row)) == one for row in tetra):
            candidates.append(a)
    check(len(candidates) == 21 and all(len(set(a)) == 1 for a in candidates),
          "full tetrahedron")
    check(all(set(row) == set(G) for row in mul)
          and all(set(col) == set(G) for col in zip(*mul)), "cancellation")
    for g, subgroup in zip(cycles, groups):
        solutions = []
        for x, t in product(candidates, repeat=2):
            a = x + t
            if all(triple(*(a[i] for i in row)) == g for row in rows[-2:]):
                solutions.append((a[0], a[4]))
        expected = {(x, mul[inv[g]][x]) for x in subgroup}
        check(set(solutions) == expected and len(solutions) == 3, "module")
    print("A5 has 60 elements. Full tetrahedron solutions 21, full module solutions 3 per cycle.")


def obstruction(mask):
    """Prove a nonempty proper difference support impossible for every pin."""
    changed = {i for i in range(8) if mask >> i & 1}
    if any(len(changed.intersection(row)) == 1 for row in rows):
        return "singleton"
    # Two cyclically ordered tetrahedron lines with the same first two
    # changed names must have the same third value. It cannot change in
    # just one of these two lines. All lines used here meet the mask.
    rotations = [row[i:]+row[:i] for row in rows[:8] for i in range(3)]
    for u, v, w in rotations:
        if {u, v, w} <= changed:
            if any((u, v, h) in rotations for h in set(range(8))-changed):
                return "common pair"
    # When all of T changes and X does not, x3 t1 t2 = g reads x3 t^(-1).
    # All four lines in T are active, so the full tetrahedron table applies.
    check(changed == set(T), ("unexplained difference", mask))
    return "inverse"


def check_masks():
    blocked = {d: obstruction(d) for d in range(1, 255)}
    forms = comparisons = 0
    for active in range(1 << len(rows)):
        allowed = 255
        for j, row in enumerate(rows):
            if not (active >> j & 1):
                for i in row:
                    allowed &= ~(1 << i)
        free = allowed
        while True:
            forms += 1
            d = free
            while d:
                if d == 255:
                    check(active == 1023 and free == 255, "full case")
                else:
                    check(d in blocked, "proper support not blocked")
                comparisons += 1
                d = (d-1) & free
            if not free:
                break
            free = (free-1) & allowed
    print(f"Internal active/free profiles {forms}, nonempty difference cases {comparisons}.")
    print("Proper supports excluded by cancellation rules", dict(Counter(blocked.values())))


def check_join(slots):
    # A fully free module contributes one unknown from its cyclic subgroup.
    # A rigid module contributes arbitrary constants, one per occurrence.
    n = 1 + max(slots)
    cases = solutions = 0
    for mask in range(1 << n):
        if not mask:
            # With no variable module, active and absent joins both leave
            # at most one assignment. An absent join forces this mask.
            continue
        variable = [i for i in range(n) if mask >> i & 1]
        fixed = [j for j, i in enumerate(slots) if i not in variable]
        for values in product(G, repeat=len(fixed)):
            cases += 1
            pins = dict(zip(fixed, values))
            witnesses = []
            for choice in product(*(groups[i] for i in variable)):
                lookup = dict(zip(variable, choice))
                word = [pins[j] if j in pins else lookup[i] for j, i in enumerate(slots)]
                if triple(*word) == one:
                    witnesses.append(choice)
            check(len(witnesses) <= 1, (slots, mask, values, witnesses))
            solutions += len(witnesses)
            if not fixed:
                check(witnesses == [(one,)*n], "full outlet must be the identity")
    # Count internal rows, then count the open outlet positions.
    internal = [tuple(i + 8*j for i in row) for j in range(n) for row in rows]
    join = (0, 8, 9) if n == 2 else (0, 8, 16)
    check(tuple(i//8 for i in join) == slots, "join order")
    internal.append(join)
    check(len(set(map(frozenset, internal))) == len(internal)
          and all(len(set(row)) == 3 for row in internal), "simple triples")
    outlets = [1] if n == 2 else [1, 9, 17]
    degree = Counter(i for row in internal for i in row)
    check(all(degree[i] + int(i in outlets) == 4 for i in range(8*n)), "outlets")
    print(f"{len(outlets)} outlet(s), {8*n} names, {len(internal)} internal lines."
          f" Variable join profiles {cases}, feasible {solutions}.")


def check_endpoints():
    # With one endpoint free any active connector determines it uniquely.
    # With both free all three are active and must prescribe the same uv.
    for k in G:
        pairs = [(u, v) for u, v in product(G, repeat=2) if triple(u, v, k) == one]
        check(pairs == [(u, mul[inv[u]][inv[k]]) for u in G], "endpoint relation")
        check(len({v for _, v in pairs}) == 60, "inverse bijection")
    good = 0
    for x, y, z in product(G, repeat=3):
        targets = {inv[x], inv[y], inv[z]}
        good += len(targets) == 1
    check(good == 60, "inconsistent connector targets")
    print("Endpoint relations are bijections. Exactly 60 of 216000 target triples agree.")


if __name__ == "__main__":
    check_full()
    check_masks()
    for a, b in combinations(groups, 2):
        check(set(a) & set(b) == {one}, "subgroup intersection")
        check(len({mul[x][y] for x in a for y in b}) == 9, "product ambiguity")
    check_join((0, 1, 1))
    check_join((0, 1, 2))
    check_endpoints()
