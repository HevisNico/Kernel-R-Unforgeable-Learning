"""Small independent checks for Sublogarithmic loss at the midpoint.

Python 3.10+, standard library. The tiny parameters test identities, not
the asymptotic existence estimates or the large extractors.
"""
from collections import Counter
from itertools import combinations, product

from check_rank import basis, rank, span


def mul(x, y):
    """GF(16) in the basis 1, X, X^2, X^3 with X^4 = X + 1."""
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x & 16:
            x ^= 19
    return z


def field_rank(rows):
    pivots = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            if v[i]:
                if i not in pivots:
                    inv = next(x for x in range(1, 16) if mul(x, v[i]) == 1)
                    pivots[i] = [mul(x, inv) for x in v]
                    break
                v = [x ^ mul(v[i], y) for x, y in zip(v, pivots[i])]
    return len(pivots)


def power(x, j):
    a = 1
    for _ in range(j):
        a = mul(a, x)
    return a


def trace(z):
    return z ^ power(z, 2) ^ power(z, 4) ^ power(z, 8)


def check_windows():
    # Three cyclic bits per window, at most one 1. Delta = 2.
    I = [i for i in range(15) if all(
        ((i * 17 >> j) & 7).bit_count() <= 1 for j in range(4))]
    assert sorted(2 * i % 15 for i in I) == I
    B = [0, 1]
    C = sorted({i + b for i in I for b in B})
    mon = [tuple(power(x, j) for x in range(1, 16)) for j in range(15)]
    tr = [tuple(trace(mul(y, c)) for y in mon[i])
          for i in I for c in (1, 2, 4, 8)]
    assert {u for row in tr for u in row} == {0, 1}
    masks = span(basis(sum(v << j for j, v in enumerate(row)) for row in tr))
    assert len(masks) == 1 << len(I)
    assert min(x.bit_count() for x in masks if x) >= 2
    products = 0
    for e, j in product(masks, B):
        v = [x if (e >> i) & 1 else 0 for i, x in enumerate(mon[j])]
        assert field_rank([mon[c] for c in C] + [v]) == len(C)
        products += 1
    # Shorten C and B-dual on every possible support using the ranks
    # of restrictions to its complement and to the support, respectively.
    supports = 0
    for S in range(1 << 15):
        s = S.bit_count()
        dim_c = len(C) - field_rank(
            [mon[c][i] for c in C] for i in range(15) if not S >> i & 1)
        dim_d = s - field_rank(
            [mon[b][i] for b in B] for i in range(15) if S >> i & 1)
        assert dim_c * 15 <= s * len(C)
        assert dim_d * 15 <= s * (15 - len(B))
        if s < 2:
            assert dim_c == dim_d == 0
        supports += 1
    print(f"Cyclic windows: {len(masks)} binary masks, {products} products, "
          f"{supports} shortened supports")


def submasks(h):
    x = h
    while True:
        yield x
        if not x:
            break
        x = (x - 1) & h


def check_lifts():
    # Three blocks of three pairs. A swap mask flips an even number of blocks.
    mask = lambda v: sum(7 << (3 * i) for i in range(3) if v >> i & 1)
    E = [mask(v) for v in (0, 3, 5, 6)]
    P = [0o111, 0o333]
    U = [[p & e for e in E] for p in P]
    offsets = [0, 0o444]
    lifts = [[y << 1 for y in range(256)],
             [(y << 1) ^ ((y >> 6 & 1) << 8) for y in range(256)]]
    for i in range(2):
        assert len({g ^ p for g in lifts[i] for p in (0, P[i])}) == 512
        assert all(e & P[i] in U[i] for e in E)
    assert lifts[0] != lifts[1] and lifts[0][:64] == lifts[1][:64]
    passing = rejected = decoded = doubles = 0
    for H in range(512):
        if H.bit_count() != 6:
            continue
        def size(delta):
            return len({(u ^ v ^ (e & (offsets[1] ^ delta))) & H
                        for u, v, e in product(U[0], U[1], E)})
        if any(size(delta) < 64 for delta in (0, 256)):
            rejected += 1
            continue
        passing += 1
        cosets = [{a: min((a ^ u) & H for u in words) for a in range(512)}
                  for words in U]
        for y in range(256):
            z = [lifts[i][y] ^ offsets[i] for i in (0, 1)]
            seen = set()
            for a, e in product(submasks(H), E):
                c = tuple(cosets[i][a ^ (e & z[i])] for i in (0, 1))
                assert c not in seen
                seen.add(c)
                decoded += 1
        for bit in (1, 8, 64):
            if bit & H:
                # Any one such double is supported on both parity generators.
                assert all(bit & p for p in P)
                for a, b, v, z, e in product(range(2), repeat=5):
                    c = a ^ v ^ (e & z)
                    d = b ^ v ^ ((1 ^ e) & z)
                    assert (c ^ d ^ z) == (a ^ b)
                    doubles += 1
    assert min(passing, rejected, decoded, doubles)
    print(f"Different lifts: {passing} passing and {rejected} failing hit sets, "
          f"{decoded} distinct decodings, {doubles} double-hit recoveries")


def check_votes():
    # Incidence over GF(2). Retain seven of eight voters.
    lines = [{2 * x + (((v >> 1 & x).bit_count() ^ v) & 1)
              for x in range(4)} for v in range(8)]
    assert all(len(line) == 4 for line in lines)
    assert all(sum(x in line for line in lines) == 4 for x in range(8))
    # Every pair of evaluations at distinct arguments is uniform.
    for i, j in combinations(range(4), 2):
        law = Counter((sorted(line)[i] % 2, sorted(line)[j] % 2)
                      for line in lines)
        assert sorted(law.values()) == [2] * 4
    profiles = 0
    for good in range(256):
        counts = [sum((good >> i) & 1 for i in line) for line in lines]
        assert sum(counts) == 4 * good.bit_count()
        assert sum((2 * v - good.bit_count()) ** 2 for v in counts) <= 32
        profiles += 1
    # Conditional on the retained edge sums, each affected voter's
    # deleted sum is a fresh fair bit. Enumerate their entire joint law.
    histories = 0
    for s in range(1, 4):
        for removed in combinations(range(8), s):
            hit = sum(1 << i for i, line in enumerate(lines[:-1])
                      if set(removed) & line)
            assert all(line.difference(removed) for line in lines[:-1])
            law = Counter()
            for v, diff in product(range(128), submasks(hit)):
                p = int(v.bit_count() >= 4)
                full = int((v ^ diff).bit_count() >= 4)
                law[p, full] += 1
                histories += 1
            assert law[0, 0] == law[1, 1]
            assert law[1, 0] == law[0, 1] > 0
            # Three independent bits. The disagreement conditioned on
            # a prescribed variant label has the unconditional rate.
            total = sum(law.values())
            equal = law[0, 0] + law[1, 1]
            for label in range(8):
                mass = agree = 1
                for j in range(3):
                    a = label >> j & 1
                    mass *= law[a, 0] + law[a, 1]
                    agree *= law[a, a]
                assert 8 * (mass - agree) == total**3 - equal**3
    # Pointwise comparison for all possible variant activations and decisions.
    comparisons = 0
    for active, decisions, full in product(range(16), range(16), range(4)):
        real = (decisions >> full) & 1
        surplus = (active & ~(1 << full)).bit_count()
        assert (active & decisions).bit_count() <= real + surplus
        comparisons += 1
    print(f"Vote: {profiles} good-chunk profiles, {histories} joint histories, "
          f"{comparisons} pointwise comparisons")


def check_toeplitz():
    tests = 0
    for m, n in product(range(1, 7), range(1, 6)):
        for mask in range(1, 1 << n):
            counts = Counter()
            for v in range(1 << (m + n - 1)):
                value = sum((((v >> i) & mask).bit_count() & 1) << i
                            for i in range(m))
                counts[value] += 1
            assert len(counts) == 1 << m and set(counts.values()) == {1 << (n - 1)}
            tests += 1
    print(f"Toeplitz extensions: {tests} uniform nonzero combinations")


if __name__ == "__main__":
    check_windows()
    check_lifts()
    check_votes()
    check_toeplitz()
