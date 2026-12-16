"""Finite checks for Changing the cut for each rectangle. Standard library only."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def masks(n, count):
    for positions in combinations(range(n), count):
        yield sum(1 << j for j in positions)


def bit(x, j):
    return (x >> j) & 1


def parity(x):
    return x.bit_count() & 1


def intervals():
    laws = 0
    for n in range(2, 13):
        for size in range(1, n):
            side = (1 << size) - 1
            for j in range(1, n):
                hist = Counter((J & side).bit_count() for J in masks(n, j))
                N = comb(n, j)
                mu = F(j * size, n)
                assert sum(h * t for h, t in hist.items()) == mu * N
                var = F(size * (n - size) * j * (n - j), n * n * (n - 1))
                assert sum(t * (h - mu)**2 for h, t in hist.items()) == var * N
                for h, t in hist.items():
                    assert t * comb(n, size) == N * comb(j, h) * comb(n - j, size - h)
                laws += 1
    # Shortest interval of at least 90 percent mass in the symmetric law.
    widths = []
    for k in (64, 256, 1024, 4096):
        need = 9 * comb(2 * k, k)
        acc = 0
        coefficient = comb(k, k // 2)
        for t in range(k + 1):
            if t % 2:
                r = (t + 1) // 2
                coefficient = coefficient * (k // 2 - r + 1) // (k // 2 + r)
            acc += coefficient**2
            if 10 * acc >= need:
                widths.append(t)
                break
    print(f"Hypergeometric laws: {laws}, 90% interval widths at k=64,256,1024,4096: {widths}")


def one_batch():
    # The first bit switches between two four-bit blocks. Candidate zero
    # suffices by translating both blocks by the candidate.
    A = (31, 1 + (15 << 5))
    real = {x for x in range(1024) if x & A[bit(x, 0)] == bit(x, 0)}
    assert len(real) == 64
    cost = hit = tests = 0
    for J in masks(10, 5):
        accepted = set()
        for z, side in enumerate(A):
            q = (J & side).bit_count()
            # R=2, L=1, w=1/2, tau=1. The outside side is unrestricted.
            if q >= 2:
                matches = {x for x in range(1024) if (x ^ z) & J & side == 0}
                assert len(matches) == 2**(10 - q)
                assert {x for x in real if bit(x, 0) == z} <= matches
                accepted.update(matches)
        hit += len(real & accepted)
        cost += len(accepted)
        tests += 1
    gap = F(hit, len(real) * tests) - F(cost, 1024 * tests)
    assert gap > 0
    print(f"One-batch test: {tests} read sets, exact gap: {gap}")


def shared_columns():
    # All pairs of ternary rows with six positions, 2 means undefined.
    rows = list(product(range(3), repeat=6))
    signatures = []
    for row in rows:
        equal = useful = 0
        for p, (i, j) in enumerate(combinations(range(6), 2)):
            equal |= (row[i] == row[j]) << p
            useful |= (row[i] == row[j] != 2) << p
        domain = sum((row[i] != 2) << p for p, (i, j) in enumerate(combinations(range(6), 2)))
        signatures.append((equal, useful, domain))
    seen = usable = 0
    for (e, t, u), (f, v, w) in product(signatures, repeat=2):
        pairs = e & f
        assert pairs & u == pairs & t
        assert pairs & w == pairs & v
        seen += 1
        usable += bool(pairs & (u | w))
    print(f"Ternary column tests: {seen}, with a usable repeated pair: {usable}")


def disjoint():
    # The selector z is the parity of all ten inputs. Each layout uses a
    # different cut, one local selector per side and two outputs per side.
    cuts = [(tuple(range(5)), tuple(range(5, 10))),
            (tuple(range(0, 10, 2)), tuple(range(1, 10, 2)))]
    cells = defaultdict(set)
    fibre = Counter()

    def pack(x, side):
        return sum(bit(x, j) << t for t, j in enumerate(side))

    for x in range(1024):
        z = parity(x)
        a, b = [pack(x, side) for side in cuts[z]]
        u, v = a & 1, b & 1
        y = (((a >> 1) & 3) ^ (v + 2*z), ((b >> 1) & 3) ^ (u + 2*z))
        cells[y, z, u, v, parity(a)].add((a, b))
        fibre[y] += 1
    assert len(fibre) == 16 and set(fibre.values()) == {64}
    for (y, z, u, v, w), points in cells.items():
        left = [a for a in range(32) if a & 1 == u and parity(a) == w
                and ((a >> 1) & 3) ^ (v + 2*z) == y[0]]
        right = [b for b in range(32) if b & 1 == v and parity(b) == z ^ w
                 and ((b >> 1) & 3) ^ (u + 2*z) == y[1]]
        assert points == set(product(left, right))
    assert len(cells) == 256 and sum(map(len, cells.values())) == 1024
    print(f"Disjoint cover: {len(fibre)} equal fibres, {len(cells)} rectangles on two cuts")


def joint_hits():
    # Fixed local selector bits in two three-bit sides leave two bits each.
    # A shared parity fixes one relation between the two remaining words.
    maps = [[parity(a & x) ^ c for x in range(4)]
            for a, c in product(range(4), range(2))]
    checks = strict = 0
    for z in range(2):
        pts = [(a, b) for a, b in product(range(4), repeat=2) if (a ^ b) & 1 == z]
        hit_masks = [sum((not f[a] and not g[b]) << i for i, (a, b) in enumerate(pts))
                     for f, g in product(maps, repeat=2)]
        for T in range(1 << len(pts)):
            counts = [(T & mask).bit_count() for mask in hit_masks]
            mu = F(T.bit_count(), 4)
            assert sum(counts) == len(counts) * mu
            points = [p for i, p in enumerate(pts) if bit(T, i)]
            joint = sum(F(1, 8 if a == c or b == d else 16)
                        for (a, b), (c, d) in product(points, repeat=2)
                        if (a, b) != (c, d))
            assert sum(n * (n - 1) for n in counts) == len(counts) * joint
            assert joint <= mu * (mu + 2**(3-1-1) + 2**(3-1-1))
            p = F(sum(n > 0 for n in counts), len(counts))
            assert p >= mu - joint / 2
            checks += 1
            strict += p > mu - joint / 2
    print(f"Affine pair counts: {checks} subsets on 64 map pairs, strict first-hit bounds: {strict}")


def suffixes():
    # At five first visits the verifier has stored one bit of state.
    # It then reads two new bits and uses them to choose an old bit to reread.
    groups = defaultdict(set)
    for x in range(256):
        P = 1 | (1 << (1 + bit(x, 0))) | (7 << 3)
        v = bit(x, 3) & bit(x, 4)
        groups[v, P].add(x & P)
    assert sum(map(len, groups.values())) == 32
    checks = nonempty = changed = 0
    for table in range(256):
        def accepted(v, a, b):
            pos = 3 + ((b >> 6) % 3)
            return bit(table, (4 * v) + (2 * bit(a, pos)) + bit(b, 7))

        E = set()
        for x in range(256):
            if accepted(bit(x, 3) & bit(x, 4), x, x):
                E.add(x)
        for H in range(1, 9):
            V = Counter()
            flags = 0
            for (v, P), prefixes in groups.items():
                sizes = Counter((j, bit(a, j)) for a in prefixes for j in range(8) if bit(P, j))
                good = [a for a in prefixes if all(sizes[j, bit(a, j)] >= H
                                                  for j in range(8) if bit(P, j))]
                flags += len(prefixes) - len(good)
                for b in range(256):
                    if b & P:
                        continue
                    if any(accepted(v, a, b) for a in good):
                        V[v, P] += 1
                        assert sum((a | b) in E for a in prefixes) >= H
            assert H * sum(V.values()) <= len(E)
            assert flags <= len(groups) * 11 * (H - 1)
            nonempty += bool(V)
            changed += 0 < flags < 32
            checks += 1
    print(f"Suffix tests with rereads: {checks}, nonempty: {nonempty}, partial flagging: {changed}")


def checkpoints():
    # Integer powers check the rounding estimate without floating point.
    count = 0
    for n in range(2, 60):
        for k in range(1, n):
            for p in range(1, 6):
                remaining = [next(x for x in range(k, n+1)
                                  if x**p >= n**(p-j) * k**j) for j in range(p+1)]
                for a, b in combinations(remaining, 2):
                    # k (1-b/a) >= k (1-(k/n)^(1/p)) - 1
                    assert n * max(0, k*b - a)**p <= k * (a*k)**p
                    count += 1
    print(f"Rounded checkpoint inequalities: {count}")


if __name__ == "__main__":
    intervals()
    one_batch()
    shared_columns()
    disjoint()
    joint_hits()
    suffixes()
    checkpoints()
