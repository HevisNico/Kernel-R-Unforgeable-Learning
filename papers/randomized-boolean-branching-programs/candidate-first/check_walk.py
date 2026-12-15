"""Finite checks for walk.tex. Run with Python 3.10+ and assertions enabled."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb
from random import Random


def ceil_log(x):
    return (x - 1).bit_length()


def neighbour(x, y, i, q):
    """Four bits select one of eight moves or eight copies of the loop."""
    if i >= 8:
        return x, y
    sign = -1 if i & 4 else 1
    bit = i & 1
    if i & 2:
        return x, (y + sign * (2 * x + bit)) % q
    return (x + sign * (2 * y + bit)) % q, y


def parameters():
    """Check Theorem D using integers only, including the endpoints in d."""
    for t in (3, 5, 7, 10, 20):
        R = 32 * (t + 5)
        assert 31**R * (32 << t) <= 32**R
        j = 14
        while 512 * R * (j + 3) << t > 1 << j:
            j += 1
        trials = 0
        for exponent in (j + 5, j + 12, 100, 1031, 2000, 10001):
            n = 1 << exponent
            b = ceil_log(n)
            a = b + (b + 15) // 16
            outer = n // a
            dimension = 15 * outer // 16
            r = n - b * dimension
            dmax = n >> j
            assert n <= 10 * r and 6 * r <= n
            assert (outer - dimension + 1) * ((a + 255) // 256) > dmax
            for d in (1, 2, 3, 4, dmax // 3, dmax - 1, dmax):
                k = n - d
                g = ceil_log(2 * (k + 2))
                ell = 12 + 4 * t + ceil_log(g)
                D = ceil_log((4 * n + d - 1) // d)
                T = d * D
                h = min(d, (2 * T // g).bit_length() - 1)
                L = 1 << h
                S = ceil_log(16 * T << t)
                N = 1 << S
                v = d + ell - S
                assert 0 <= v <= r and T <= g * L <= 2 * T and L <= 4 * d
                assert L * (1 << ell) >= N * (128 << (3 * t))
                assert T + 2 * d + L + g * L <= 6 * T
                assert 4 * R * (N - 1) <= n // 4
                assert 2 * r + 4 * R * (N - 1) <= n - r - S
                assert k - ell == (n - r - S) + (r - v)
                assert v + S == d + ell
                trials += 1
        print(f"eta = 2^-{t}, cutoff = 2^-{j}, {trials} parameter sets")


def mul(a, b):
    """Multiply in GF(32) modulo X^5 + X^2 + 1."""
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        if a & 32:
            a ^= 37
        b >>= 1
    return result


# A small example of (2) with n=20, d=2, r=5, ell=2, S=1, v=3.
# The systematic projection recovers the element of GF(32) in the low bits.
COLS = (1, 2, 4, 8, 16) + tuple(i for i in range(1, 21) if i & (i - 1))
TABLE = [sum(((x & c).bit_count() & 1) << j for j, c in enumerate(COLS))
         for x in range(32)]
INV = [0] + [next(b for b in range(32) if mul(a, b) == 1) for a in range(1, 32)]
PRODUCTS = [[mul(a or 1, b) for b in range(32)] for a in range(32)]


def vertex(Y, s):
    a, b = Y & 31, (Y >> 5) & 31
    return neighbour(a, b, Y >> 10, 32) if s else (a, b)


def phi(y, z):
    Y, y0 = y >> 2, y & 3
    s, u = z >> 3, z & 7
    a, b = vertex(Y, s)
    return (Y << 6) ^ (s << 5) ^ TABLE[PRODUCTS[a][(u << 2) | y0] ^ b]


def decode(x):
    w = x & 31
    offset = (x ^ TABLE[w]) >> 5
    Y, s = offset >> 1, offset & 1
    a, b = vertex(Y, s)
    packed = PRODUCTS[INV[a or 1]][w ^ b]
    return (Y << 2) | (packed & 3), (s << 3) | (packed >> 2)


def bijection():
    for i in range(20):
        for j in range(i):
            pairs = Counter(((x >> i) & 1, (x >> j) & 1) for x in TABLE)
            assert pairs == {k: 8 for k in product(range(2), repeat=2)}
    for y in range(1 << 16):
        for z in range(16):
            assert decode(phi(y, z)) == (y, z)
    print("All 190 coordinate pairs are onto. All 1048576 inputs round-trip.")


def variance_check():
    rng = Random(94)
    count = 0
    for _ in range(12):
        i, j0, j1 = rng.sample(range(20), 3)
        offset, y0 = rng.getrandbits(20), rng.getrandbits(2)

        def leaf(x):
            first = (x >> i) & 1
            return 2 * first + ((x >> (j1 if first else j0)) & 1)

        samples = []
        # The variance proof uses the actual zero multiplier before repair.
        for a, b in product(range(32), repeat=2):
            samples.append(Counter(leaf(offset ^ TABLE[mul(a, (u << 2) | y0) ^ b])
                                   for u in range(8)))
        for labels in range(16):
            scores = [sum(row[j] for j in range(4) if (labels >> j) & 1)
                      for row in samples]
            p = Fraction(labels.bit_count(), 4)
            assert sum(scores) == len(scores) * 8 * p
            assert sum((x - 8 * p)**2 for x in scores) == len(scores) * 8 * p * (1 - p)
            count += 1
    print(f"Pairwise mean and exact variance verified on {count} labelled tests.")


def walk_check():
    q = 4
    vertices = list(product(range(q), repeat=2))
    trans = [Counter(neighbour(*v, j, q) for j in range(16)) for v in vertices]
    assert all(trans[i][v] == trans[j][u]
               for i, u in enumerate(vertices) for j, v in enumerate(vertices))

    def advance(vec):
        return [sum(row[y] * x for row, x in zip(trans, vec)) for y in vertices]

    rng = Random(100)
    mass = [1] * 16
    den = 16
    times = (0, 2, 3, 5)
    R = 8
    for t in range(6):
        if t:
            for _ in range(R):
                mass = advance(mass)
                den *= 16
        if t in times:
            bad = set(rng.sample(range(16), 3))
            mass = [x if i in bad else 0 for i, x in enumerate(mass)]
    p = Fraction(3, 16)
    assert 0 < Fraction(sum(mass), den) <= p * (p + Fraction(31, 32)**R)**3
    eta, N = Fraction(1, 8), 128
    j = int(eta * N)
    assert comb(N, j) * (eta / 16)**j < Fraction(1, 2**j)
    print("Walk symmetry, four non-consecutive hits and binomial bound verified.")


def public_permutation():
    def sigma(t):
        return ((t & 3) ^ ((t >> 2) & 3) ^ ((t & 3) * ((t >> 3) & 3))) & 3

    walk = [(0, 3)]
    for i in (3, 5, 1):
        walk.append(neighbour(*walk[-1], i, 32))
    for m in range(1, 6):
        group = Counter()
        out = Counter()
        for x in range(128):
            t = x & 31
            s = (x >> 5) ^ sigma(t)
            a, b = walk[s]
            value = PRODUCTS[INV[a or 1]][t ^ b]
            y = value & ((1 << m) - 1)
            u = value >> m
            restored_t = PRODUCTS[a][(u << m) | y] ^ b
            assert (((s ^ sigma(restored_t)) << 5) | restored_t) == x
            group[s] += 1
            out[y] += 1
        assert len(group) == 4 and set(group.values()) == {32}
        assert len(out) == 1 << m and set(out.values()) == {128 >> m}
    print("One public walk, nonlinear mask and exact balance for five lengths verified.")


def shifted_pairs():
    rng = Random(100)
    for _ in range(12):
        t, w = rng.sample(range(32), 2)
        c, e, f, g = (rng.randrange(32) for _ in range(4))
        pairs = {(mul(a ^ c, t) ^ b ^ e, mul(a ^ f, w) ^ b ^ g)
                 for a, b in product(range(32), repeat=2)}
        assert len(pairs) == 1024
    print("Point-specific shifts preserve all ordered pairs in 12 tests.")


def affine_predictions():
    """Test (5) with candidate-dependent lines and an imperfect prediction."""
    n, t, L = 8, 7, 3
    cube = range(1 << n)

    def parity(z):
        return z.bit_count() & 1

    def choices(line, previous):
        # C_y is the hyperplane orthogonal to the line direction. For the
        # second check take the complement that vanishes at a pivot.
        pivot = previous & -previous
        vertices = [v for v in cube if not parity(v & line) and not v & pivot]
        assert len(vertices) == 1 << (t - int(bool(previous)))
        radius = (n - previous.bit_count()) // 2

        def short(v):
            return (v & ~previous).bit_count() <= radius

        # A translate of a clique can always include zero.
        u, v = next((u, v) for u, v in combinations(vertices[1:], 2)
                    if short(u) and short(v) and short(u ^ v))
        return (u, v, u ^ v)

    for j in (1, 2):
        assert 1 << (t - j + 1) >= comb(n + L, L - 1)
        d = n - (n >> j)
        hits = 0
        correct = 0
        for x in cube:
            y = x if x % 4 else x ^ 255
            line = (37 * y) % 254 + 1
            correct += (x ^ y) in (0, line)
            for u in choices(line, 0):
                for v in choices(line, u) if j == 2 else (0,):
                    assert (u | v).bit_count() <= d
                    # Count ideal matches to the same equations directly.
                    hits += not (parity((x ^ y) & u) or parity((x ^ y) & v))
                    assert sum(not (parity((z ^ y) & u) or parity((z ^ y) & v))
                               for z in cube) == len(cube) >> j
        beta = Fraction(correct, len(cube))
        real = Fraction(hits, len(cube) * comb(L, 2)**j)
        assert beta == Fraction(3, 4)
        assert real >= beta + (1 - beta) * Fraction(L - 2, 2 * (L - 1))**j
    print("Candidate-dependent affine predictions verified at beta = 3/4 for j = 1, 2.")


def linear_thresholds():
    """Optimize over adaptive trees for the eight-column binary simplex example."""
    n = 8
    # The columns of H are all three-bit vectors, including zero.
    def header(x):
        y = 0
        for i in range(n):
            if (x >> i) & 1:
                y ^= i
        return y

    values = [header(x) for x in range(1 << n)]
    assert Counter(values) == {a: 32 for a in range(8)}

    @cache
    def sums(mask, word):
        if mask == 255:
            # Density of X given H(X)=a, minus its unconditional density,
            # measured in units of one uniform atom.
            return tuple(8 * int(values[word] == a) - 1 for a in range(8))
        bit = (mask + 1) & ~mask
        return tuple(x + y for x, y in zip(sums(mask | bit, word),
                                          sums(mask | bit, word | bit)))

    @cache
    def optimum(mask, word, d):
        if mask.bit_count() == d:
            return tuple(max(0, x) for x in sums(mask, word))
        branches = []
        for i in range(n):
            bit = 1 << i
            if not mask & bit:
                left = optimum(mask | bit, word, d)
                right = optimum(mask | bit, word | bit, d)
                branches.append(tuple(x + y for x, y in zip(left, right)))
        return tuple(map(max, zip(*branches)))

    for d, j in enumerate((0, 0, 0, 0, 1, 1, 2, 3)):
        scores = optimum(0, 0, d)
        assert all(Fraction(v, 1 << n) == 1 - Fraction(1, 1 << j) for v in scores)
    print("Exact adaptive advantages on eight bits for d = 0 to 7: 0 0 0 0 1/2 1/2 3/4 7/8.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    parameters()
    bijection()
    variance_check()
    walk_check()
    public_permutation()
    shifted_pairs()
    affine_predictions()
    linear_thresholds()
