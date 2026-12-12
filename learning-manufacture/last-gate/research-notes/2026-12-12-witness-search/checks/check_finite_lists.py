"""Finite checks for Kernel R, Two finite lists (Python 3.10+).

The low m bits of each integer encode the input. Each product uses two
linear masks over (1, x, earlier products) from low to high bits.
Call survivors(A, B, m, gates) to test one trace. These examples do
not quantify over all asymptotic traces.
"""
from fractions import Fraction
from itertools import product
from random import Random


def indices(a):
    while a:
        x = a & -a
        yield x.bit_length() - 1
        a -= x


def reduction(x, base):
    while x:
        i = x.bit_length() - 1
        if i not in base:
            break
        x ^= base[i]
    return x


def insert(x, base):
    x = reduction(x, base)
    if x:
        base[x.bit_length() - 1] = x


def state(x, m, gates):
    if not 0 <= x < (1 << m):
        raise ValueError("point outside the cube")
    v = 1 | (x << 1)
    for j, (a, b) in enumerate(gates, m + 1):
        if min(a, b) < 0 or max(a, b) >= (1 << j):
            raise ValueError("gate uses an unavailable bit")
        v |= (((v & a).bit_count() & (v & b).bit_count()) & 1) << j
    return v


def moments(v):
    # Pack the lower triangle, equivalent to using the upper triangle.
    w = 0
    for j in indices(v):
        w |= (v & ((1 << (j + 1)) - 1)) << (j * (j + 1) // 2)
    return w


def survivors(A, B, m, gates):
    """Return H_B(T;A) for a fixed trace by elimination over F_2."""
    base = {}
    for y in B:
        insert(moments(state(y, m, gates)), base)
    return {x for x in A if not reduction(moments(state(x, m, gates)), base)}


def check_constants():
    F = Fraction
    eta, z, w = F(1, 4096), F(5, 2), F(1, 1024)
    a, b, c = z - 1, 1 - w, 1 + (z - 1) * eta
    M = (a + b*c)**2 / (4*a*b)
    assert M == F(48843311462401, 46866683133952)
    # The power 6144 clears all fractional exponents.
    assert 2**2319 * M**6144 < z**2048 * F(2047, 2048)**12288
    assert 5*F(1, 65536) < eta
    assert F(1, 4096) / (1 - F(1, 32768)) < F(1, 2048)
    for m in range(1, 81):
        for r in range(81):
            u = m + r + 1
            enc = 2*r*m + r*(r+1) + 1 + (m+r)*u//2
            assert 2*enc <= 3*u*u
    print("Exact inequality (8) and 6480 description size checks")


def check_strong_criterion():
    F = Fraction
    # For the union bound on readouts, ln(2) < 7/10 by the exponential series.
    c = F(7, 10)
    assert 1+c+c*c/2+c**3/6 > 2
    assert F(3, 2)*c + F(1, 16) - 4*F(39, 128) < 0
    assert (F(11, 8)-1)*F(4, 3) == F(1, 2)
    # The upper bound on the two errors is affine in alpha and g.
    for a, g in [(1, 0), (0, 1)]:
        theta = F(3*a+g, 2)
        assert F(a, 2)-theta*F(2, 5) <= -F(g, 5)
        assert theta*F(1, 3)-F(2*a+g, 4) <= -F(g, 12)
    cases = 0
    for r in range(4, 161):
        t = 1 << ((r//4).bit_length()-1)
        for k in range(4, 161):
            b = (k//2).bit_length()-1
            q = F(1, 1 << b)
            if 2*b > r:
                assert k != r
                continue
            assert F(2, k) <= q < F(4, k)
            assert b-1+2*(t-1) <= r
            assert F(k*t*t, 8) > F(k*r*r, 512)
            assert q*(1-q*F(k, 8)) >= F(1, k)
            cases += 1
    print(cases, "budget and threshold pairs for the strict rank test")

    # Build both trees of Section 5.5, restricting one to a slice.
    m = 7
    gates = []
    def append(a, b):
        out = 1 << (m+1+len(gates))
        gates.append((a, b))
        return out
    def tree(root, bits):
        leaves = [root]
        for j in bits:
            children = []
            for v in leaves:
                w = append(v, 1 << (1+j))
                children.extend((v ^ w, w))
            leaves = children
        return leaves
    mask = append(1 ^ 2, 1 ^ 4)
    mask = append(mask, 1 ^ 8)
    left = tree(mask, [3, 4])
    right = tree(1, [5, 6])
    assert len(gates) == 8
    for x in range(1 << m):
        v = state(x, m, gates)
        address = ((x>>3)&1)*8 + ((x>>4)&1)*4 + ((x>>5)&1)*2 + ((x>>6)&1)
        for i, (a, b) in enumerate(product(left, right)):
            hit = (v & a).bit_count() & (v & b).bit_count() & 1
            assert hit == (x % 8 == 0 and i == address)
    print("2048 bin indicators restricted to a slice")


def check_moments():
    # Compare all linear readouts of the moments of a four-bit state.
    m = 2
    tests = 0
    for a, b in product(range(8), repeat=2):
        gates = [(a, b)]
        W = [moments(state(x, m, gates)) for x in range(4)]
        accepts = [sum((((w & q).bit_count() & 1) << x) for x, w in enumerate(W))
                   for q in range(1 << 10)]
        for neg in range(1, 15):
            B = set(indices(neg))
            A = set(range(4)) - B
            H = survivors(A, B, m, gates)
            sound = [d for d in accepts if not d & neg]
            for x in A:
                hits = sum((d >> x) & 1 for d in sound)
                assert 2*hits == (0 if x in H else len(sound))
            tests += 1
    # A nontrivial dependence. Cube parity annihilates quadratics.
    assert survivors({7}, set(range(7)), 3, []) == {7}
    assert not survivors({7}, set(range(7)), 3, [(2, 4)])
    print(tests, "duality cases and the three-bit cube")


def check_hashes():
    # All affine maps from three bits to two bits.
    hits = [[0] * 8 for _ in range(8)]
    for a, b in product(range(16), repeat=2):
        labels = []
        for x in range(8):
            v = 1 | x << 1
            labels.append(((a & v).bit_count() & 1) | (((b & v).bit_count() & 1) << 1))
        for x in range(8):
            for y in range(8):
                hits[x][y] += labels[x] == labels[y]
    for x, y in product(range(8), repeat=2):
        assert hits[x][y] == (256 if x == y else 64)
    print("256 affine hashes and all pair collisions")


def check_layers():
    # If every joint choice of layers has a bad bin,
    # one bin must be bad for every one of its layers.
    choices = list(product(range(3), repeat=3))
    for matrix in range(512):
        def bad(i, j):
            return bool(matrix & (1 << (3*i+j)))
        lhs = all(any(bad(i, case[i]) for i in range(3)) for case in choices)
        rhs = any(all(bad(i, j) for j in range(3)) for i in range(3))
        assert lhs == rhs
    print("512 quantifier checks on three bins and three layers")


def check_router():
    rng = Random(1977)
    for n in range(1, 101):
        pts = rng.sample(range(1 << 12), n)
        pending = set(pts)
        stages, width = [], 0
        while pending:
            size = len(pending)
            h = (2*size - 1).bit_length()
            assert width % (1 << h) == 0
            for _ in range(1000):
                rows = [rng.randrange(1 << 12) for _ in range(h)]
                def code(x):
                    return sum(((x & a).bit_count() & 1) << j for j, a in enumerate(rows))
                buckets = {}
                for x in pending:
                    buckets.setdefault(code(x), []).append(x)
                single = {b: xs[0] for b, xs in buckets.items() if len(xs) == 1}
                if 2*len(single) >= size:
                    break
            else:
                raise AssertionError("no suitable hash found")
            stages.append((width, rows, single))
            pending.difference_update(single.values())
            width += 1 << h
        assert width <= 8*n
        addresses = {}
        for x in pts:
            for offset, forms, values in stages:
                i = sum(((x & a).bit_count() & 1) << j for j, a in enumerate(forms))
                if i in values:
                    assert values[i] == x and (offset | i) == offset + i
                    addresses[x] = offset + i
                    break
        assert len(set(addresses.values())) == n
    print("100 routing tests, 5050 unique assignments")


def check_synchronization():
    # Three address bits followed by seven data bits. The first data bit
    # plays the role of the omitted row. At each address, positives must
    # meet three to seven literal tests on distinct positions.
    m = 10
    rng = Random(176)
    tests = 0
    for _ in range(8):
        targets = [rng.randrange(1 << 7) for _ in range(8)]
        lengths = [3 + (j % 5) for j in range(8)]
        A = {j | (v << 3) for j, v in enumerate(targets)}
        def accepts(x):
            j = x & 7
            return not (((x >> 3) ^ targets[j]) & ((1 << lengths[j]) - 1))
        B = {x for x in range(1 << m) if not accepts(x)}
        gates = []

        def append(a, b):
            out = 1 << (m+1+len(gates))
            gates.append((a, b))
            return out

        # All functions of the address are available as affine combinations.
        indicators = [1]
        for j in range(3):
            new = []
            for p in indicators:
                q = append(p, 1 << (j+1))
                new += [p ^ q, q]
            indicators = new
        def table(f):
            v = 0
            for j in range(8):
                if f(j):
                    rev = int(f"{j:03b}"[::-1], 2)
                    v ^= indicators[rev]
            return v

        def literal(position):
            # Index -1 denotes the constant factor one.
            v = table(lambda j: position(j) < 0 or
                      not (targets[j] >> position(j)) & 1)
            for i in range(7):
                flag = table(lambda j: position(j) == i)
                if flag:
                    v ^= append(flag, 1 << (4+i))
            return v

        left = literal(lambda j: 0)
        for k in range(1, 5):
            factor = literal(lambda j: k if k < lengths[j]-2 else -1)
            left = append(left, factor)
        right = literal(lambda j: lengths[j]-2)
        c = literal(lambda j: lengths[j]-1)
        assert survivors(A, B, m, gates) == A
        out = append(left, right)
        assert not survivors(A, B, m, gates)
        for x in range(1 << m):
            v = state(x, m, gates)
            assert bool((v & out) and ((v & c).bit_count() & 1)) == accepts(x)
            tests += 1
    print("8 synchronized traces on", tests, "binary evaluations")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_constants()
    check_strong_criterion()
    check_moments()
    check_hashes()
    check_layers()
    check_router()
    check_synchronization()
