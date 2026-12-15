#!/usr/bin/env python3
"""Exact scalar, pattern and incidence checks for the two-read note."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def margins():
    rate = F(3, 10)**6 * F(7, 10)**14
    p = F(499, 500)
    assert (p * 60**3)**499 * rate**500 > F(103, 100)**499
    # h(t)+t log 59 <= t log(59 e/t), for t=10^-4.
    assert 59 * 3 * 10000 < 2**21
    assert 3 * F(21, 10000) < F(1, 2) * F(1, 51)
    print("Three-centre margin at p=1:", 60**3 * rate)


def single_centre():
    # Coefficients by number of blue copies in eight independent draws.
    counts = Counter()
    for bits in product((0, 1), repeat=8):
        if bits[::2] == bits[1::2] and len(set(bits)) == 2:
            counts[sum(bits)] += 1
    assert counts == {2: 4, 4: 6, 6: 4}
    # Equality of polynomials of degree at most eight via nine evaluations.
    for i in range(9):
        p = F(i, 8)
        t = p * (1 - p)
        mass = sum(a * p**j * (1 - p)**(8-j) for j, a in counts.items())
        assert mass == 4*t*t - 16*t**3 + 14*t**4
        assert mass <= 4*t*t * (1 - 2*t)**2 <= F(1, 16) < F(14, 60)
    print("Single-centre splits by blue copy count:", sorted(counts.items()))


def patterns(rng):
    # Index zero is the common row. The three private rows at each
    # variable follow one another. Each pattern selects one per variable.
    blue = [set((1+a, 4+b, 7+c)) for a, b, c in product(range(3), repeat=3)]
    assert len(blue) == 27
    assert [sum(i in b for b in blue) for i in range(10)] == [0] + [9]*9
    # Exhaust prescribed patterns on the neighbourhood, testing private
    # disagreement separately at each possible subset of changed centres.
    tests = 0
    for b in blue:
        for changed in product(range(2), repeat=3):
            mixed = [changed[j // 3] if j+1 in b else 0 for j in range(9)]
            inconsistent = [len(set(mixed[j:j+3])) > 1 for j in range(0, 9, 3)]
            assert tuple(inconsistent) == changed
            tests += 1

    # A certificate can touch at most one row at a good root.
    direct = 0
    for _ in range(30):
        owners = [rng.randrange(10) for _ in range(rng.randrange(1, 10))]
        for b in blue:
            required = [int(i in b) for i in owners]
            u = sum(required)
            v = len(owners) - u
            actual = 0
            for bits in product(range(2), repeat=len(owners)):
                if all(c == (e in b) for e, c in zip(owners, bits)):
                    actual += 3**sum(bits) * 7**(len(bits) - sum(bits))
                direct += 1
            assert actual == 3**u * 7**v
    print("Private disagreement cases:", tests, "predicate colourings:", direct)


def paths(rng):
    # Each hypergraph variable occurs once in each of four partitions.
    # This deterministic incidence test does not require the tree event.
    n = 99
    rows = []
    for _ in range(4):
        order = rng.sample(range(n), n)
        rows.extend(set(order[i:i+3]) for i in range(0, n, 3))
    m = len(rows)
    assert all(sum(x in row for row in rows) == 4 for x in range(n))
    near = [{i for i, other in enumerate(rows) if row & other} for row in rows]
    assert max(map(len, near)) <= 10
    close = {tuple(sorted(pair)) for group in near for pair in combinations(group, 2)}
    checks = 0
    for _ in range(60):
        length = rng.randrange(2*m + 1)
        path = [rng.randrange(m) for _ in range(length)]
        for width in (1, 2, 4, 9, 16, 29):
            segments = [set(path[i:i+width]) for i in range(0, length, width)]
            bad = {e for e, group in enumerate(near) if any(len(group & s) > 1 for s in segments)}
            short = {tuple(sorted((u, v))) for i, u in enumerate(path)
                     for v in path[i+1:i+width+1] if u != v} & close
            assert len(bad) <= 10 * len(short)
            hits = sum(len(s) for s in segments)
            assert hits <= 2*m
            good = [i for i in range(m) if i not in bad and len(near[i]) == 10]
            other = sum(len((near[e] - {e}) & s) for e in good for s in segments)
            own = sum(e in s for e in good for s in segments)
            assert other <= 9*hits and own <= hits
            assert other <= 3*6*m and 3*own + 2*other <= 3*14*m
            checks += 1
    print("Query paths and widths:", checks)


if __name__ == "__main__":
    random = Random(501217)
    margins()
    single_centre()
    patterns(random)
    paths(random)
