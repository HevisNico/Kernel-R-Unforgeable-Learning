"""Deterministic finite checks for the two common-batch papers. Python 3.10+."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, log2


def rates():
    """Verify the displayed example and its strict slack, in bits."""
    def divergence(d, q):
        return d * log2(d / q) + (1 - d) * log2((1 - d) / (1 - q))

    rate = divergence(0.25, 0.5)
    assert 3**12 > 2**19  # Equivalent to 16 * rate > 3.
    c, q, eta, cap = 5.30, 0.49999, 0.00006, 200000
    assert c * divergence(0.25, q) > 1 + 2 * eta
    assert -c * log2(1 - 1 / cap) < eta
    print(f"One-bit coefficient {1 / rate:.10f}")
    print(f"Fixed-position fraction {1 / (16 * rate):.10f}")


def entropy():
    """Both inequalities for a binomial type, after clearing denominators."""
    count = 0
    for n in range(1, 161):
        for j in range(n + 1):
            term = comb(n, j) * j**j * (n - j)**(n - j)
            assert term <= n**n <= (n + 1) * term
            count += 1
    return count


def exceptions():
    """A nonexception can share the short address of an exception."""
    count = 0
    for width in range(2, 5):
        for mask in range(1, 1 << (1 << (width - 1))):
            keys = [(i << 1) | ((i + mask) % 2)
                    for i in range(1 << (width - 1)) if mask >> i & 1]
            labels = {a: (a + mask).bit_count() % 2 for a in keys}
            for x in range(1 << width):
                hits = [(x >> 1) == (a >> 1) for a in keys]
                p = int(log2(width))

                def column(bits):
                    out = 0
                    for i in range(0, len(keys), p):
                        subsets = [0]
                        for hit in hits[i:i + p]:
                            subsets += [v | hit for v in subsets]
                        index = sum(b << j for j, b in enumerate(bits[i:i + p]))
                        out |= subsets[index]
                    return out

                candidate = sum(column([a >> j & 1 for a in keys]) << j
                                for j in range(width))
                present = column([1] * len(keys))
                assert bool(present and candidate == x) == (x in labels)
                if x in labels:
                    assert column([labels[a] for a in keys]) == labels[x]
                count += 1
    return count


def interpolation():
    """Products of separating literals give unit vectors on selected points."""
    count = 0
    for n in range(1, 9):
        for keys in combinations(range(8), n):
            for x in keys:
                factors = [(x ^ y) & -(x ^ y) for y in keys if x != y]
                for z in keys:
                    assert all((z & f) == (x & f) for f in factors) == (x == z)
                count += 1
    return count


def tables():
    """All short single-column tables, including incomplete last groups."""
    count = 0
    for n in range(1, 13):
        for q in range(1, min(6, n) + 1):
            for word in range(1 << n):
                groups = {}
                for group in range((n + q - 1) // q):
                    pattern = (word >> (q * group)) % (1 << q)
                    groups.setdefault(pattern, []).append(group)
                for i in range(n):
                    value = any(i // q in group and (pattern >> (i % q)) & 1
                                for pattern, group in groups.items())
                    assert value == bool((word >> i) & 1)
                count += 1
    return count


def sampling():
    """The without-replacement bound, compared with exact tails."""
    count = 0
    for n in range(1, 23):
        for b in range(1, n + 1):
            for h in range(1, b + 1):
                for a in range(n + 1):
                    good = sum(comb(a, j) * comb(n - a, b - j)
                               for j in range(h, b + 1))
                    prob = Fraction(good, comb(n, b))
                    assert prob <= comb(b, h) * Fraction(a, n)**h
                    count += 1
    return count


def dot(x, y):
    return (x & y).bit_count() % 2


def xor_gadgets():
    """Enumerate all extensions of a masked parity chain in 3-CNF."""
    count = 0
    for n in range(1, 5):
        for r, x in product(range(1 << n), repeat=2):
            valid = []
            for y in range(1 << n):
                a = 0
                for j in range(n):
                    b, z = (x & r) >> j & 1, (y >> j) & 1
                    if not ((a or b or not z) and (a or not b or z)
                            and (not a or b or z) and (not a or not b or not z)):
                        break
                    a = z
                else:
                    valid.append(a)
            assert valid == [dot(x, r)]
            count += 1
    return count


def walsh():
    """Allow each synthetic output bit to depend on the entire matrix."""
    count = 0
    for n, t in [(1, 2), (2, 2), (3, 2), (2, 3)]:
        for x in range(1 << n):
            for seed in range(7):
                q = 1 << t
                hist = [0] * q
                masks = [[0] * (1 << n) for _ in range(q)]
                for rows in product(range(1 << n), repeat=t):
                    total = sum((i + seed) * r for i, r in enumerate(rows))
                    guess = (total**2 + 3 * rows[-1] + rows[0] * rows[-1] + seed) % q
                    label = sum(dot(x, r) << i for i, r in enumerate(rows))
                    hist[guess ^ label] += 1
                    for a in range(1, q):
                        r = 0
                        for i, row in enumerate(rows):
                            if a >> i & 1:
                                r ^= row
                        assert dot(a, label) == dot(r, x)
                        masks[a][r] += 1
                assert all(k == 1 << (n * (t - 1)) for h in masks[1:] for k in h)
                coeff = [sum((-1)**dot(a, z) * hist[z] for z in range(q))
                         for a in range(q)]
                for z in range(q):
                    assert sum((-1)**dot(a, z) * coeff[a] for a in range(q)) == q * hist[z]
                    assert abs(q * hist[z] - coeff[0]) <= (q - 1) * max(map(abs, coeff[1:]))
                    count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    rates()
    for check in (entropy, exceptions, interpolation, tables, sampling, xor_gadgets, walsh):
        print(f"{check.__name__} {check()} cases")

