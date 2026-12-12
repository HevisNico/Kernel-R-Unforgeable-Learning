"""Finite checks for Kernel R, One exact loss.

Use Python 3.10+ with assertions. All calculations are binary and use
only the standard library. The asymptotic hypotheses remain untested.
"""
from functools import reduce
from itertools import combinations, product
from operator import xor
from random import Random


def xor_sum(xs):
    return reduce(xor, xs, 0)


def phi(z):
    return (z & (z >> 1) & 1) ^ ((z >> 2) & (z >> 3) & 1)


def lifts():
    basis = ((0, 1, 2, 4, 8), (12, 14, 13, 3, 11))
    out = {}
    for value, points in enumerate(basis):
        assert all(phi(z) == value for z in points)
        for size in (1, 3, 5):
            for subset in combinations(points, size):
                key = (xor_sum(subset), value)
                assert key not in out
                out[key] = subset
    assert len(out) == 32
    for z0 in range(16):
        out[z0, phi(z0)] = (z0,)
    for (z0, value), pts in out.items():
        assert len(pts) % 2 == 1
        assert xor_sum(pts) == z0
        assert all(phi(z) == value for z in pts)
    print("32 decoder fiber lifts")
    return out


def check_mixed(L):
    # A basis of all unary functions (16 indicators per slot).
    checked = 0
    nonzeros = 0
    for a0, b0, u, v in product(range(16), range(16), range(2), range(2)):
        A, B = L[a0, u], L[b0, v]
        pts = list(product(A, B))
        assert xor_sum(phi(a)*phi(b) for a, b in pts) == u*v
        for bit in (1, 2, 4, 8):
            # Correlation of the active wire change with a different slot.
            assert xor_sum(bool((a ^ a0) & bit) for a, b in pts) == 0
            same = cross = 0
            for a, b in pts:
                if (a ^ a0) & bit:
                    same ^= 1 << a
                    cross ^= 1 << b
            assert cross == 0
            expected = xor_sum(1 << a for a in A if (a ^ a0) & bit)
            assert same == expected
            if u == phi(a0):
                assert same == 0
            nonzeros += bool(same)
            checked += 1
    assert nonzeros > 0
    print(checked, "mixed terms including", nonzeros,
          "nonzero unary corrections")


def check_gluing():
    # Each block has two bits. Each region Y_j excludes one value.
    # Perturb the local extensions outside their good regions.
    rng = Random(1073)
    q = 4
    bad = [3, 0, 2, 1]
    sub = [0, 3, 1, 2]
    def good(x, j):
        return ((x >> (2*j)) & 3) != bad[j]
    def reset(x, subset):
        for j in range(q):
            if subset >> j & 1:
                x = (x & ~(3 << (2*j))) | (sub[j] << (2*j))
        return x
    # Each bit encodes a different monomial of degree less than q.
    masks = [u for u in range(1 << (2*q)) if u.bit_count() < q]
    ev = [sum(1 << i for i, u in enumerate(masks) if x & u == u)
          for x in range(1 << (2*q))]
    dirty = [rng.getrandbits(len(masks)) for _ in range(q)]
    def local(x, j):
        return ev[x] ^ (0 if good(x, j) else dirty[j])
    outside = 0
    for x in range(1 << (2*q)):
        glued = 0
        for subset in range(1, 1 << q):
            j = (subset & -subset).bit_length()-1
            r = reset(x, subset)
            assert good(r, j)
            for k in range(q):
                if good(x, k):
                    assert good(r, k) and local(r, j) == local(r, k)
            glued ^= local(r, j)
        assert glued == ev[x]
        outside += all(not good(x, j) for j in range(q))
    assert outside == 1
    # At degree q, cancellation in (12) can fail.
    x = sum((sub[j] ^ 1) << (2*j) for j in range(q))
    def example(y):
        return int(all(((y >> (2*j)) ^ sub[j]) & 1 for j in range(q)))
    assert xor_sum(example(reset(x, i)) for i in range(1 << q)) == 1
    print(len(masks)*len(ev), "gluing evaluations including points outside the union")
    print("Negative control at degree q passed")


def rank(rows):
    base = {}
    for r in rows:
        while r:
            i = r.bit_length()-1
            if i not in base:
                base[i] = r
                break
            r ^= base[i]
    return len(base)


def check_addresses():
    # One background bit, three addresses and three active entries.
    # Each 128-bit vector acts on the entire truth table of B.
    def point(bg, t, v):
        return 1 << (64*bg + 8*t + v)
    def row(bg, choices, tables):
        keys = [range(2) if c is None else [c] for c in choices]
        r = 0
        for t in product(*keys):
            v = tuple((tab >> bit) & 1 for tab, bit in zip(tables, t))
            r ^= point(bg, sum(x << i for i, x in enumerate(t)),
                       sum(x << i for i, x in enumerate(v)))
        return r
    cubes, squares = [], []
    for tabs in product(range(4), repeat=3):
        for bg in range(2):
            cubes.append(row(bg, [None]*3, tabs))
        for fixed in range(3):
            for c in range(2):
                keys = [None]*3
                keys[fixed] = c
                squares.append(row(0, keys, tabs) ^ row(1, keys, tabs))
    assert rank(cubes) == 54
    assert rank(cubes+squares) == 81
    # Seven coordinates grouped as the background and the three pairs (t_s, v_s).
    groups = [8, 16, 32, 1, 2, 4, 64]
    labels = [0, 1, 2, 0, 1, 2, 3]
    polys = []
    for mask in range(128):
        used = {labels[i] for i, bit in enumerate(groups) if mask & bit}
        if len(used) <= 2:
            polys.append(sum(1 << p for p in range(128) if p & mask == mask))
    assert rank(polys) == 128-rank(cubes+squares) == 47
    assert not any((p & r).bit_count() & 1 for p in polys for r in cubes+squares)
    # Background times v_0 v_1. Triple differences alone miss this term.
    witness = sum(1 << p for p in range(128) if p & 67 == 67)
    assert not any((witness & r).bit_count() & 1 for r in cubes)
    assert any((witness & r).bit_count() & 1 for r in squares)
    print("Address ranks 54 and 81, kernel dimension 47")


def check_pairs():
    # Choose two addressed tuples freely and tune the sum with a third.
    count = 0
    for i, j, z0 in product(range(16), repeat=3):
        k = i ^ j ^ z0
        assert i ^ j ^ k == z0
        count += 1
    # Anchored reconstruction of every quadratic table on three binary slots.
    for table in range(256):
        if table.bit_count() % 2:
            continue
        def value(z):
            return (table >> z) & 1
        for ref, target in product(range(8), repeat=2):
            I = [1 << i for i in range(3) if (ref ^ target) >> i & 1]
            y = value(ref)
            for a in I:
                y ^= value(ref) ^ value(ref ^ a)
            for a, b in combinations(I, 2):
                y ^= value(ref) ^ value(ref ^ a) ^ value(ref ^ b) ^ value(ref ^ a ^ b)
            assert y == value(target)
    print(count, "background adjustments and 8192 anchored reconstructions")


def check_cubic():
    def det(x, y, z):
        return int(rank([x, y, z]) == 3)
    assert sum(det(*v) for v in product(range(8), repeat=3)) == 168
    for h in range(1, 5):
        ones = []
        zeros = []
        for x in range(1 << (3*h)):
            a = [(x >> (3*i)) & 7 for i in range(h)]
            buf = 1 | (x << 1)
            for i, bit in enumerate(a):
                buf |= int(bit & 3 == 3) << (3*h+1+i)
            (ones if xor_sum(v == 7 for v in a) else zeros).append(buf)
        def moments(v):
            out = 0
            while v:
                j = v.bit_length()-1
                out |= v << (j*(j+1)//2)
                v ^= 1 << j
            return out
        for gates in (h-1, h):
            mask = (1 << (3*h+1+gates))-1
            negs = [moments(v & mask) for v in zeros]
            pos = [moments(v & mask) for v in ones]
            r = rank(negs)
            if gates == h-1:
                assert rank(negs+pos) == r
            else:
                # Explicit quadratic readout equal to the label.
                def decoder(v):
                    return xor_sum(((v >> (3*h+1+i)) & (v >> (3+3*i))) & 1
                                 for i in range(h))
                assert all(decoder(v) == 1 for v in ones)
                assert all(decoder(v) == 0 for v in zeros)
    print("Cubic example, 168 invertible matrices and four cube sizes")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_mixed(lifts())
    check_gluing()
    check_addresses()
    check_pairs()
    check_cubic()
