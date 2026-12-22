"""Finite tests for Sections 9–15 of witnesses.tex. Python 3.10+, standard library."""

from fractions import Fraction
from functools import reduce
from itertools import combinations, product
from math import log2
from operator import xor
from random import Random


def dot(a, x):
    return (a & x).bit_count() & 1


def mat(rows, x):
    return sum(dot(row, x) << i for i, row in enumerate(rows))


def combine(rows, v):
    return reduce(xor, (r for i, r in enumerate(rows) if v >> i & 1), 0)


def translations():
    """Enumerate all laws on four masks with masses in quarters."""
    masks = range(4)
    cases = zeros = 0
    for w in product(range(5), repeat=4):
        if sum(w) != 4:
            continue
        variance = 0
        for rows in product(masks, repeat=2):
            shift = [combine(rows, u) for u in masks]
            mass = [sum(w[a ^ t] for t in shift) for a in masks]
            variance += sum((m - 4) ** 2 for m in mass)
            zeros += mass.count(0)
            for x, replies in product(masks, range(16)):
                z = mat(rows, x)
                target = sum(w[r] * (-1) ** (dot(r, x) ^ (replies >> r & 1))
                             for r in masks)
                weighted = plain = 0
                for a in masks:
                    # Use reply zero when the translated mass vanishes.
                    score = 0
                    for u, t in enumerate(shift):
                        r = a ^ t
                        bit = (replies >> r & 1) ^ dot(u, z)
                        score += w[r] * (-1) ** (bit ^ dot(a, x))
                    weighted += score
                    plain += Fraction(score, mass[a]) if mass[a] else (-1) ** dot(a, x)
                assert weighted == 4 * target
                assert 4 * abs(plain - target) <= sum(abs(m - 4) for m in mass)
                cases += 1
        # The average is over 16 matrices and four shifts, with g scaled by 4.
        assert Fraction(variance, 16 * 4 * 16) == Fraction(sum(t*t for t in w) - 4, 16)
    print(f"Translated correlations {cases}, zero-mass queries {zeros}")


def inner_lists():
    """Check moments over U and all Walsh coefficients on three input bits."""
    cases = 0
    for signs in range(256):
        f = [(-1) ** (signs >> a & 1) for a in range(8)]
        for row in (0, 3, 5):
            totals = []
            for u in product(range(8), repeat=2):
                matrix = (row, *u)
                masks = [combine(matrix, a) for a in range(8)]
                scores = [sum(f[r] * (-1) ** dot(a, y) for a, r in enumerate(masks))
                          for y in range(8)]
                assert sum(c*c for c in scores) == 64
                totals.append(scores)
            for x in range(8):
                # The score of the true pair equals the sum over v of G(U^t v).
                g = [sum(f[r] * (-1) ** dot(r, x) for r in (a, a ^ row))
                     for a in range(8)]
                avg = Fraction(sum(g), 8)
                mean = g[0] + 3 * avg
                var = 3 * (Fraction(sum(t*t for t in g), 8) - avg*avg)
                scores = [s[mat((row, *u), x)]
                          for s, u in zip(totals, product(range(8), repeat=2))]
                assert sum(scores) == 64 * mean
                assert sum(t*t for t in scores) == 64 * (var + mean*mean)
                cases += len(scores)
    print(f"Inner correlations {cases}, all mean, variance and Parseval identities hold")


# GF(16) in the basis 1, X, X^2, X^3 with X^4 = X + 1.
Q = 16


def mul(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        a = (a << 1) ^ (0b10011 if a & 8 else 0)
        b >>= 1
    return value


inverses = {a: next(b for b in range(1, Q) if mul(a, b) == 1) for a in range(1, Q)}


def power(a, j):
    return reduce(mul, (a for _ in range(j)), 1)


def evaluate(w, a, b):
    return reduce(xor, (mul(t, mul(power(a, i), power(b, j)))
                        for (i, j), t in w.items()), 0)


def add(w, key, t):
    w[key] = w.get(key, 0) ^ t
    if not w[key]:
        del w[key]


def leading(w, k):
    return max((i + (k-1)*j, j) for i, j in w)


def interpolate(points, k, d):
    basis = [{(0, j): 1} for j in range(d + 1)]
    for a, b in points:
        scores = [evaluate(w, a, b) for w in basis]
        active = [j for j, t in enumerate(scores) if t]
        if not active:
            continue
        before = [leading(w, k) for w in basis]
        p = min(active, key=before.__getitem__)
        pivot = basis[p]
        for j in active:
            if j == p:
                continue
            ratio = mul(scores[j], inverses[scores[p]])
            for key, t in pivot.items():
                add(basis[j], key, mul(t, ratio))
        basis[p] = {}
        for (i, j), t in pivot.items():
            add(basis[p], (i+1, j), t)
            add(basis[p], (i, j), mul(a, t))
        before[p] = (before[p][0] + 1, p)
        assert [leading(w, k) for w in basis] == before
    assert all(not evaluate(w, a, b) for w in basis for a, b in points)
    return min(basis, key=lambda w: leading(w, k))


def strip(w):
    r = min(i for i, j in w)
    return {(i-r, j): t for (i, j), t in w.items()}


def branch(w, c):
    z = {}
    for (i, j), t in w.items():
        for h in range(j+1):
            # A binomial coefficient is odd exactly for submasks.
            if h & j == h:
                add(z, (i+h, h), mul(t, power(c, j-h)))
    return strip(z)


def degree_at_zero(w):
    return max(j for (i, j) in w if i == 0)


def paths(w, k):
    live = [((), strip(w))]
    d = degree_at_zero(live[0][1])
    for _ in range(k):
        old = sum(degree_at_zero(p) for _, p in live)
        live = [(prefix + (c,), branch(p, c))
                for prefix, p in live for c in range(Q) if not evaluate(p, 0, c)]
        assert len(live) <= old <= d
        assert sum(degree_at_zero(p) for _, p in live) <= old
    return {prefix for prefix, _ in live}


def outer_lists():
    """Small parameters with a direct degree test on each trial."""
    rng = Random(287)
    trials = 128
    for trial in range(trials):
        # The polynomials may agree at zero. Adjoin a repeated constraint.
        labels = {(rng.randrange(Q), rng.randrange(Q)) for _ in range(2)}
        points = [(a, c ^ mul(a, slope)) for c, slope in sorted(labels)
                  for a in rng.sample(range(Q), 13)]
        points.append(points[0])
        rng.shuffle(points)
        w = interpolate(points, 2, 6)
        assert leading(w, 2)[0] < 13
        assert labels <= paths(w, 2)
    for c, slope in product(range(Q), repeat=2):
        # X^3 (Y + c + slope X)^4 in characteristic two.
        w = {(3, 4): 1}
        add(w, (3, 0), power(c, 4))
        add(w, (7, 0), power(slope, 4))
        assert paths(w, 2) == {(c, slope)}
    print(f"Field lists {trials} with missing symbols, repeated-root polynomials {Q**2}")


def inverse(rows):
    n = len(rows)
    work = [row | (1 << (i+n)) for i, row in enumerate(rows)]
    for i in range(n):
        pivot = next((j for j in range(i, n) if work[j] >> i & 1), None)
        if pivot is None:
            return None
        work[i], work[pivot] = work[pivot], work[i]
        for j in range(n):
            if j != i and work[j] >> i & 1:
                work[j] ^= work[i]
    return [t >> n for t in work]


def short_sums(rows, k):
    return {reduce(xor, group, 0) for size in range(k+1)
            for group in combinations(rows, size)}


def bases():
    """Test the greedy choice with easy unit masks and short dependent rows."""
    n, h, k = 18, 7, 4
    rng = Random(1977)
    identity = [1 << i for i in range(n)]
    checks = 0
    for _ in range(24):
        r = [rng.randrange(1 << n) for _ in range(h)]
        bad = set(identity) | {0} | {rng.randrange(1 << n) for _ in range(16)}
        a = []
        m = identity.copy()
        for i in range(n):
            sums = short_sums(m[:i], k-1)
            allowed = []
            nonsingular = 0
            forbidden = 0
            for v in range(1 << h):
                row = identity[i] ^ combine(r, v)
                ok = inverse(m[:i] + [row] + m[i+1:]) is not None
                hits = any((row ^ b) in sums for b in bad)
                nonsingular += ok
                forbidden += hits
                if ok and not hits:
                    allowed.append(v)
            assert nonsingular >= 1 << (h-1)
            assert forbidden < 1 << (h-1)
            a.append(rng.choice(allowed))
            m[i] ^= combine(r, a[-1])
        all_sums = short_sums(m, k) - {0}
        assert all_sums.isdisjoint(bad)
        checks += len(all_sums)
        small = inverse([(1 << j) ^ combine(a, row) for j, row in enumerate(r)])
        assert small is not None
        assert inverse(m) == [e ^ combine(r, combine(small, v)) for e, v in zip(identity, a)]
    print(f"Greedy bases 24, nonempty sums checked {checks}, inverse identities hold")


if __name__ == "__main__":
    threshold = 1 / (0.75 * log2(3) - 1)
    assert 5.30 / 1.0001 > threshold
    print(f"Coefficient after encoding {5.30 / 1.0001:.9f} > {threshold:.9f}")
    translations()
    inner_lists()
    outer_lists()
    bases()
