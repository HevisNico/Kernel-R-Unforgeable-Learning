#!/usr/bin/env python3
"""Finite checks for the equivariant replacement letter. Standard library only."""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb, prod
from random import Random


def scan(x, p):
    s = 0
    out = []
    for z in x:
        s = (s + z) % p
        out.append(s)
    return out


def check_spacing():
    n = 9
    cases = tails = 0
    for p in (2, 3, 5):
        for w in range(1, 6):
            k = (w + 1) // 2
            positions = list(combinations(range(n), w))
            for letters in product(range(1, p), repeat=w):
                selected = [i for i, t in enumerate(scan(letters, p)) if t][:k]
                assert len(selected) == k
                lengths = Counter()
                weights = Counter()
                for pos in positions:
                    x = [0] * n
                    for i, a in zip(pos, letters):
                        x[i] = a
                    t = sum(v != 0 for v in scan(x, p))
                    gaps = pos + (n,)
                    d = sum(gaps[i + 1] - gaps[i] for i in selected)
                    assert k <= d <= t
                    lengths[d] += 1
                    weights[t] += 1
                    cases += 1
                for D in range(n + 1):
                    count = sum(v for t, v in lengths.items() if t <= D)
                    small = sum(v for t, v in weights.items() if t <= D)
                    hypergeom = sum(comb(D, j) * comb(n - D, w - j) for j in range(k, w + 1))
                    assert small <= count == hypergeom
                    assert count * n**k <= len(positions) * comb(w, k) * D**k
                    tails += 1
    print("Spacing cases:", cases, "exact tail checks:", tails)


def code(n, p, rng):
    first = rng.sample(range(n), n)
    second = rng.sample(range(n), n)

    def forward(y):
        a = scan([y[j // 8] for j in first], p)
        return scan([a[j] for j in second], p)

    def suffix_permute(x, perm):
        s = scan(x[::-1], p)[::-1]
        a = [0] * len(s)
        for i, j in enumerate(perm):
            a[j] = s[i]
        return a

    def transpose(x):
        a = suffix_permute(suffix_permute(x, second), first)
        return [sum(a[j:j + 8]) % p for j in range(0, n, 8)]

    return forward, transpose


def dot(x, y, p):
    return sum(a * b for a, b in zip(x, y)) % p


def apply(A, x, p):
    return [dot(row, x, p) for row in A]


def directions(A, allowed, p):
    """Select pivot columns and lift all coordinate vectors onto those columns."""
    d = len(A)
    cols = list(allowed)
    rows = [[row[j] for j in cols] + [int(i == k) for k in range(d)]
            for i, row in enumerate(A)]
    pivots = []
    for j in range(len(cols)):
        i = len(pivots)
        pick = next((r for r in range(i, d) if rows[r][j]), None)
        if pick is None:
            continue
        rows[i], rows[pick] = rows[pick], rows[i]
        mult = pow(rows[i][j], -1, p)
        rows[i] = [(u * mult) % p for u in rows[i]]
        for k in range(d):
            if k != i:
                rows[k] = [(u - rows[k][j] * v) % p for u, v in zip(rows[k], rows[i])]
        pivots.append(cols[j])
        if len(pivots) == d:
            break
    assert len(pivots) == d
    lifts = []
    for k in range(d):
        out = [0] * len(A[0])
        for i, j in enumerate(pivots):
            out[j] = rows[i][len(cols) + k]
        assert apply(A, out, p) == [int(k == i) for i in range(d)]
        lifts.append(out)
    return set(pivots), lifts


def check_code_and_differences():
    rng = Random(915)
    n = 128
    trials = corners = bases = 0
    for p in (2, 3, 5):
        for _ in range(20):
            forward, transpose = code(n, p, rng)
            for _ in range(10):
                x = [rng.randrange(p) for _ in range(n)]
                y = [rng.randrange(p) for _ in range(n // 8)]
                assert dot(forward(y), x, p) == dot(y, transpose(x), p)
                trials += 1

        # Use five encoder rows to supply one degree-two and one degree-three term.
        # This small fixture checks the algebra, not the asymptotic choice of dimensions.
        for _ in range(40):
            forward, transpose = code(n, p, rng)
            A = [forward([int(i == j) for j in range(n // 8)]) for i in range(5)]
            distance = min(sum(v != 0 for v in forward(list(c) + [0] * (n // 8 - 5)))
                           for c in product(range(p), repeat=5) if any(c))
            if distance >= 12:
                break
        assert distance >= 12
        assert apply(A, x, p) == transpose(x)[:5]
        for h in (2, 3):
            offset = 0 if h == 2 else 2
            for _ in range(8):
                used = set()
                lifts = []
                for i in range(h):
                    block = {0, 1} | set(rng.sample(range(2, n), 3))
                    allowed = sorted(set(range(n)) - block - used)
                    rng.shuffle(allowed)
                    J, li = directions(A[offset:], allowed, p)
                    assert not J & (block | used)
                    used.update(J)
                    lifts.append(li[i])
                    bases += 1
                base = [rng.randrange(p) for _ in range(n)]
                value = apply(A, base, p)
                slope = [apply(A, v, p) for v in lifts]
                shifts = [rng.randrange(p) for _ in range(h)]
                frequencies = Counter()
                for b in product(range(p), repeat=h):
                    alternating = 0
                    for corner in product((0, 1), repeat=h):
                        delta = [shifts[i] if bit else b[i] for i, bit in enumerate(corner)]
                        u = [(value[j] + sum(delta[i] * slope[i][j] for i in range(h))) % p
                             for j in range(5)]
                        alternating += (-1)**sum(corner) * (u[0] * u[1] + prod(u[2:]))
                        corners += 1
                    assert alternating % p == prod(a - c for a, c in zip(b, shifts)) % p
                    frequencies[alternating % p] += 1
                assert len({frequencies[v] for v in range(1, p)}) == 1
                assert frequencies[0] - frequencies[1] == p**h - p * (p - 1)**(h - 1)
    print("Transpose tests:", trials, "column bases:", bases, "polynomial corners:", corners)


def check_selector():
    # Test all conjugations by S5, using lexicographic indices for A5.
    S = list(permutations(range(5)))
    G = [g for g in S if sum(g[i] > g[j] for i, j in combinations(range(5), 2)) % 2 == 0]
    index = {x: i for i, x in enumerate(G)}
    autos = []
    for a in S:
        inv = [a.index(i) for i in range(5)]
        autos.append(tuple(index[tuple(a[g[inv[i]]] for i in range(5))] for g in G))
    assert len(set(autos)) == 120

    def label(frame, data):
        scores = [tuple(a[i] for i in frame) for a in autos]
        best = min(scores)
        if scores.count(best) > 1:
            return 0, False
        winner = autos[scores.index(best)]
        # The conjugation wrapper must work for any table, even a non-equivariant one.
        z = (17 + sum((j + 1) * winner[x] for j, x in enumerate(data))) % 60
        return winner.index(z), True

    rng = Random(515)
    stats = Counter()
    for _ in range(12):
        data = rng.sample(range(60), 10)
        for length in (1, 2, 4):
            frame = rng.sample(range(60), length)
            b, unique = label(frame, data)
            for t in autos:
                val, flag = label([t[x] for x in frame], [t[x] for x in data])
                assert flag == unique and val == t[b]
                stats["unique" if unique else "tie"] += 1
    assert len(stats) == 2
    print("Selector checks:", dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    check_spacing()
    check_code_and_differences()
    check_selector()
