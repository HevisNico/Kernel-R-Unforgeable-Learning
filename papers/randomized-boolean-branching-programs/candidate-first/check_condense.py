"""Finite checks for condense.tex (Python 3.10+).

These test the algebra and counting on small instances. They do not
instantiate the large-parameter constructions or prove the asymptotics.
"""
from collections import Counter
from itertools import combinations, product
from math import comb

from check_choices import gf8_mul as mul
from check_rank import basis, dot, ev, ker, on, rank, spaces, span


def transposes():
    """Both the dimension gain and the common coset fibre count."""
    dim = 3
    tests = cosets = 0
    for M in product(range(8), repeat=3):
        MT = tuple(sum(((r >> i) & 1) << j for j, r in enumerate(M))
                   for i in range(dim))
        for d in range(dim+1):
            for H in spaces(dim, d):
                perp = ker(basis(H), dim)
                g = rank(H + tuple(ev(M, x) for x in H)) - d
                dual = rank(perp + tuple(ev(MT, x) for x in perp)) - len(perp)
                assert g == dual
                tests += 1
                for a, b in ((0, 0), (3, 5)):
                    counts = Counter((a ^ x) ^ ev(M, b ^ y) for x in H for y in H)
                    assert len(counts) == 1 << (d+g)
                    assert set(counts.values()) == {1 << (d-g)}
                    cosets += 1
    print(f"Duality: {tests} gains, {cosets} pairs of cosets")


def walks():
    """Four sums and the first endpoint recover the walk, even with repeats."""
    checked = 0
    for a, x, b, y, c in product(range(8), repeat=5):
        edge_sums = (a ^ x, x ^ b, b ^ y, y ^ c)
        path = [a]
        for s in edge_sums:
            path.append(path[-1] ^ s)
        assert path == [a, x, b, y, c]
        assert a ^ c == edge_sums[0] ^ edge_sums[1] ^ edge_sums[2] ^ edge_sums[3]
        checked += 1
    print(f"Four-edge walks: {checked} reconstructions")


def merging():
    """Three interpolation nodes over F8, using a field-linear projection."""
    def weight(i, r):
        value = 1
        for j in range(3):
            if j != i:
                den = i ^ j
                inv = next(x for x in range(8) if mul(den, x) == 1)
                value = mul(value, mul(r ^ j, inv))
        return value

    def add3(x, y, z):
        return x ^ y ^ z

    def curve(triple, r):
        return add3(*(mul(weight(i, r), t) for i, t in enumerate(triple)))

    tests = 0
    for X in product(range(8), repeat=3):
        Y = (mul(X[1], X[0]), X[0] ^ 6, mul(X[2], X[2]))
        assert tuple(curve(X, r) for r in range(3)) == X
        for r in range(8):
            projected = tuple(x ^ mul(5, y) for x, y in zip(X, Y))
            assert curve(projected, r) == curve(X, r) ^ mul(5, curve(Y, r))
            tests += 1

    # Enumerate every binary relation on a two-bit half. Check that the
    # split-and-sum maps can raise the rate on all sets of four points.
    smallest = 4
    linear = list(product(range(4), repeat=2))
    for sample in combinations(range(16), 4):
        pairs = [(x & 3, x >> 2) for x in sample]
        images = [{y for x, y in pairs}]
        images.extend({x ^ ev(M, y) for x, y in pairs} for M in linear)
        smallest = min(smallest, max(map(len, images)))
    assert smallest >= 3
    print(f"Merger: {tests} projections, {comb(16, 4)} sets, least best image {smallest}")


def permanent():
    """Check a header quotient and simultaneous injection/surjection."""
    tests = 0
    for E, T in product(spaces(4, 3), spaces(4, 1)):
        annihilator = ker(basis(T), 4)
        assert on(annihilator, E) == rank(E + T) - 1
        for header in span(annihilator):
            if not on([header], E):
                continue
            U = tuple(x for x in E if not dot(x, header))
            assert len(U) == 4
            success = 0
            for row in range(16):
                if on([row], T) == 1 and on([row], U) == 1:
                    assert on([header, row], E) == 2
                    assert on([header], T) == 0
                    success += 1
            assert success
            tests += 1
    print(f"Header quotient: {tests} simultaneous rank cases")

def joint():
    """Compare adaptive leaf counts under joint candidate and answer shifts.

    The two-bit merger index, one-bit header and three-bit identifier
    payload sit outside the two translation spaces. The final bit depends
    on a linear projection of both words and one public bit.
    """
    def coordinates(x):
        low = x & 255
        return low & 3, (low >> 2) & 3, low >> 4, (x >> 8) ^ ev((165, 94), low)

    def decode(v, w, u, r):
        low = v ^ (w << 2) ^ (u << 4)
        return low ^ ((r ^ ev((165, 94), low)) << 8)

    def merged(v, w, pi, r):
        # A small linear map depending on the index, with all three inputs.
        return mul(r+1, v) ^ mul(4+r, w) ^ (7*pi)

    def initial(x):
        v, w, u, r = coordinates(x)
        header = dot(u, 7 ^ r)
        target = v ^ ev((3+header, 12 ^ r), u)
        other = dot(u, 10 ^ header)
        return r, header, target, other, u

    def last(word, u, r, h):
        return dot(mul(word, word ^ (1+h+r)), u) ^ dot(word, r+1)

    def leaf(x, add, free):
        b = dot(x, free[0]) ^ dot(add, free[0])
        addr = free[1+b]
        return b, dot(x, addr) ^ dot(add, addr)

    # A representative may use any complement. Take the smallest mask.
    n = 10
    inputs = range(1 << n)
    moves = [decode(0, w, 0, 0) for w in range(4)]
    cases = checked = shifts = 0
    for J in combinations(range(n), 3):
        mask = sum(1 << i for i in J)
        if len({m & mask for m in moves}) != 4:
            continue
        free = [1 << i for i in range(n) if not (mask >> i) & 1]
        cases += 1
        assignments = span([1 << i for i in J])
        transforms = {}
        for a, y in product(assignments, range(4)):
            vmove = decode(y, 0, 0, 0)
            rep, w = min(((a ^ vmove ^ move) & mask, w) for w, move in enumerate(moves))
            transforms[a, y] = (rep, y, w)
        assert len(set(transforms.values())) == 32
        assert len({rep for rep, y, w in transforms.values()}) == 2

        for pi in range(2):
            raw, translated = Counter(), Counter()
            for x in inputs:
                v, w, u, r = coordinates(x)
                h, y, other = initial(x)[1:4]
                tail = last(merged(v, w, pi, r), u, r, h)
                raw[x & mask, r, h, y, other, tail, leaf(x, 0, free)] += 1
            for point in inputs:
                r, h, zero, other, u = initial(point)
                if zero:
                    continue
                v, w = coordinates(point)[:2]
                shift = merged(v, w, 0, r)
                for (a, y), (rep, _, w0) in transforms.items():
                    if point & mask != rep:
                        continue
                    add = decode(y, w0, 0, 0)
                    assert initial(point ^ add) == (r, h, y, other, u)
                    word = merged(y, w0, pi, r) ^ shift
                    assert word == merged(v ^ y, w ^ w0, pi, r)
                    tail = last(word, u, r, h)
                    translated[a, r, h, y, other, tail, leaf(point, add, free)] += 1
                    shifts += 1
            assert raw == translated
            checked += len(raw)
    assert cases and checked and shifts == cases * 2048
    print(f"Joint translations: {cases} read sets, {shifts} points, {checked} nonempty bins")


def budgets():
    """Integer checks at the midpoint and on either side."""
    count = 0
    for n in (257, 512, 1024, 2048):
        for k in range(n+1):
            b = (comb(n, k)-1).bit_length()
            slack = (n+31)//32
            s = max(0, b-n+slack)
            assert 0 <= s <= slack and b-n-s <= -slack
            if 8*k <= 3*n or 8*k >= 5*n:
                assert s == 0
            if k == n//2:
                assert s > 0
            count += 1
    print(f"Advice: {count} budgets at rate 1/32")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the assertions are enabled.")
    transposes()
    walks()
    merging()
    permanent()
    joint()
    budgets()
