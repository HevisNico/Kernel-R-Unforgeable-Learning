"""Small instances of the simulation schemes. Python 3.10+, standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import log2

N = 5
WORDS = range(1 << N)
C = (0, 0b11001, 0b00111, 0b11110)
UNIFORM = {i: F(1, len(WORDS)) for i in WORDS}


def tv(a, b):
    return sum(abs(a.get(i, 0) - b.get(i, 0)) for i in a.keys() | b.keys()) / 2


def noisy(law, t):
    kernel = {i: t**i.bit_count() * (1-t)**(N-i.bit_count()) for i in WORDS}
    return {i: sum(w * kernel[x ^ i] for x, w in law.items()) for i in WORDS}


def protocol(r, s, shifts):
    p = r + s - 2*r*s
    base = {i: F(1, len(C)) for i in C}
    before = noisy(base, s)
    target = noisy(base, p)
    assert noisy(before, r) == target
    assert len({c ^ a for c, a in product(C, shifts)}) == len(C)*len(shifts)
    ideal_u = {u: sum(before[u ^ z] for z in shifts)/len(shifts) for u in WORDS}
    adjusted = Counter()
    for u in WORDS:
        if not ideal_u[u]:
            adjusted[u] += UNIFORM[u]  # arbitrary conditional at zero mass
            continue
        posterior = {z: before[u ^ z]/len(shifts)/ideal_u[u] for z in shifts}
        assert sum(posterior.values()) == 1
        for z, weight in posterior.items():
            adjusted[u ^ z] += UNIFORM[u]*weight
    assert sum(adjusted.values()) == 1
    error = tv(noisy(adjusted, r), target)
    upper = tv(ideal_u, UNIFORM)
    assert error <= tv(adjusted, before) <= upper
    if len(shifts)*len(C) == len(WORDS):
        assert error == upper == 0
    return error, upper


def two_records():
    code = (0, 0b1100, 0b0011, 0b1111)
    shifts = (0, 0b0100, 0b0001, 0b0101)
    lookup = {c ^ z: j for c in code for j, z in enumerate(shifts)}
    assert len(lookup) == 16
    pairs = Counter()
    for u in range(16):
        j = lookup[u]
        pairs[code[j], u ^ shifts[j]] += 1
    assert pairs == Counter(product(code, repeat=2))
    print("Two records: all 16 ordered pairs occur exactly once.")


def entropy(t):
    return 0.0 if not t else -t*log2(t) - (1-t)*log2(1-t)


def smoothing_check():
    """Page 4, including a regression for the sign of the information cutoff."""
    from check import subspaces
    count = 0
    for m in (1, 2, 3):
        extensions = subspaces(N-m)
        for t, a in product((F(0), F(1, 32), F(1, 4), F(1, 2)), (2, 4)):
            noise = noisy({0: F(1)}, t)
            cutoff = F(1, 1 << (m + 2*a))
            discarded = sum(w for w in noise.values() if w > cutoff)
            slack = F(1, 1 << (a//2))
            failures = 0
            squared = F(0)
            for space in extensions:
                pmf = Counter()
                retained = Counter()
                for x, w in noise.items():
                    label = min(x ^ v for v in space)
                    pmf[label] += w
                    if w <= cutoff:
                        retained[label] += w
                assert len(pmf) == 1 << m
                error = sum(abs(w-F(1, 1 << m)) for w in pmf.values()) / 2
                failures += error > discarded + slack
                squared += sum((retained[c] - (1-discarded)*F(1, 1 << m))**2 for c in pmf)
                if t == 0 and m == 1 and a == 4:
                    # The wrong cutoff m-2a would discard nothing here.
                    assert discarded == 1 and error == F(1, 2) > slack
                count += 1
            assert squared / len(extensions) <= cutoff
            assert F(failures, len(extensions)) <= slack
    print(f"Quotient smoothing checks: {count}")


def main():
    options = [(0,), (0, 1), (0, 1, 2, 3), (0, 1, 2, 3, 8, 9, 10, 11)]
    count = 0
    for r, s in product((F(0), F(1, 10), F(1, 4)), repeat=2):
        for shifts in options:
            error, upper = protocol(r, s, shifts)
            if r == F(1, 10) and s == F(1, 4):
                print(f"Shifts: {len(shifts)}, error: {error}, bound: {upper}")
            count += 1
    print(f"Exact simulation and smoothing comparisons: {count}")
    two_records()
    smoothing_check()
    for r in (0, .02, .04):
        s = (.04-r)/(1-2*r)
        cost = min(.6, 1-.6-entropy(s))
        print(f"R=0.60, p=0.04, r={r:.2f}, s={s:.4f}, informed cost={cost:.4f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    main()
