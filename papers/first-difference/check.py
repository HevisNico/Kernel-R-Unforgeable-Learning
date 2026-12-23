#!/usr/bin/env python3
"""Finite checks for the paper. Python 3.10+ and only the standard library."""
from itertools import combinations, product
from functools import reduce, lru_cache
from operator import xor
from random import Random


def xsum(a):
    return reduce(xor, a, 0)


def power2(n):
    return 1 << (n - 1).bit_length()


def field(bits):
    # K_{2d} = K_d[T]/(T^2+T+beta_d), trace(beta_d)=1.
    # In the tower basis beta_d has just its most significant bit set.
    if bits == 1:
        return lambda x, y: x & y
    b = bits // 2
    mul = field(b)
    mask = (1 << b) - 1

    @lru_cache(maxsize=16384)
    def times(x, y):
        if not x or not y:
            return 0
        if x == 1 or y == 1:
            return x * y
        a, c = x & mask, x >> b
        d, e = y & mask, y >> b
        u = mul(a, d)
        return (u ^ mul(1 << (b - 1), mul(c, e))) | ((mul(a ^ c, d ^ e) ^ u) << b)
    return times


def powfield(x, k, mul):
    z = 1
    while k:
        if k & 1:
            z = mul(z, x)
        x = mul(x, x)
        k //= 2
    return z


def inner(n, r, w, t, j, mul):
    """Integer packing. Selector bits are numbered from zero, low to high."""
    ell = power2(n + r)
    if t % (1 << j):
        return 0
    a = w | ((t >> (j + 1)) << n)
    v, ans = 1, 0
    for degree in range(1 << (r - j)):
        ans |= v << (ell * degree)
        v = mul(v, a)
    return ans


def full_blocks(n, r):
    # Main evaluation registers for small parameter pairs.
    L = 1 << r
    ell = power2(n + r)
    b = power2((128 * (n + r + 2) * L - 1).bit_length())
    k = (n + b - 1) // b
    mi, mo = field(ell), field(b)
    for bits, mul in [(ell, mi), (b, mo)]:
        for x in range(1, min(256, 1 << bits)):
            assert powfield(x, (1 << bits) - 1, mul) == 1
    start, registers = k, []
    for j in range(r):
        D = k + (n + r - 1 + (ell << (r - j)) + b - 1) // b
        probes = list(range(start, start + 3 * D))
        start += 3 * D
        registers.append((D, probes))
    assert start < 1 << b
    allw = []
    for D, probes in registers:
        grid = list(range(k))
        weights = []
        for x in probes:
            row = []
            for i in grid:
                num, den = 1, 1
                for l in grid:
                    if i != l:
                        num = mo(num, x ^ l)
                        den = mo(den, i ^ l)
                row.append(mo(num, powfield(den, (1 << b) - 2, mo)))
            assert row[0] and xsum(row) == 1
            row.extend(powfield(x, e, mo) for e in range(k, D))
            weights.append(row)
        allw.append(weights)

    # Each k evaluation symbols, including the coordinates of v, are independent.
    raw = [[int(i == j) for j in range(k)] for i in range(k)]
    rows = raw + [q[:k] for table in allw for q in table]
    rng = Random(87)
    def nonsingular(mat):
        for j in range(k):
            pivot = next((i for i in range(j, k) if mat[i][j]), None)
            if pivot is None:
                return False
            mat[pivot], mat[j] = mat[j], mat[pivot]
            for i in range(j+1, k):
                a, c = mat[j][j], mat[i][j]
                mat[i] = [mo(a, z) ^ mo(c, w) for z, w in zip(mat[i], mat[j])]
        return True
    for _ in range(120):
        assert nonsingular(rng.sample(rows, k))

    def enc(w, t, v):
        out = []
        for j, weights in enumerate(allw):
            u = inner(n, r, w, t, j, mi)
            drop = (t % (1 << j)) | ((t >> (j + 1)) << j)
            data = w | (drop << n) | (u << (n + r - 1))
            p = [(v >> (b * a)) % (1 << b) for a in range(k)] + [(data >> (b * l)) % (1 << b)
                       for l in range(len(weights[0]) - k)]
            for row in weights:
                out.append(xsum(mo(a, c) for a, c in zip(row, p)))
        return sum(a << (b * i) for i, a in enumerate(out))

    rng = Random(23122026)
    m = b * (start - k)
    ys = [rng.getrandbits(m) for _ in range(5)]
    count = 0
    if n > 2:
        for _ in range(4):
            w, v = rng.getrandbits(n), rng.getrandbits(b*k)
            row = [enc(w,t,v) for t in range(L)]
            assert not xsum(row)
            assert all((u ^ z).bit_count() >= k+1 for u,z in combinations(row, 2))
        print(f"Larger blocks: n={n}, r={r}, b={b}, ell={ell}, k={k}, m={m}, 120 rank tests")
        return
    for v in [0, 1, 73]:
        data = [[enc(w, t, v) for t in range(L)] for w in range(1 << n)]
        assert len(set(sum(data, []))) == 1 << (n+r)
        for w, row in enumerate(data):
            assert not xsum(row)
            for f, y in product(range(1 << (1 << n)), ys):
                value = xsum(((e & y).bit_count() & 1) ^ ((t == L - 1) & (f >> w))
                             for t, e in enumerate(row))
                assert value == (f >> w) & 1
                count += 1
    print(f"Main evaluation blocks: n={n}, r={r}, b={b}, ell={ell}, k={k}, m={m}")
    print(f"Complete selector cubes checked: {count}")


def inner_check():
    n, r = 1, 3
    mul = field(4)
    words = []
    for w, t in product(range(2), range(8)):
        words.append(sum(inner(n, r, w, t, j, mul) << (32*j) for j in range(r)))
    zeros = []
    for mask in range(1 << 16):
        if not xsum(words[i] for i in range(16) if mask >> i & 1):
            zeros.append(mask)
    assert zeros == [0, 255, 65280, 65535]
    print(f"Inner relations: 65536 subsets, {len(zeros)} zero sums, first nonempty size 8")

def auxiliary():
    # A full spanning list of binary linear functionals on the coefficients
    # of the product of two polynomials of degree < d.
    b, d = 16, 2
    mul = field(b)
    pivots, probes = {}, []
    basis = [1 << i for i in range(b)]
    dot = lambda v, w: (v & w).bit_count() & 1
    for z in range(1000, 1 << b):
        powers = [powfield(z, j, mul) for j in range(2*d-1)]
        for ell in basis:
            row = sum(dot(ell, mul(w, a)) << (j*b+i)
                      for j,w in enumerate(powers) for i,a in enumerate(basis))
            while row and row.bit_length() in pivots:
                row ^= pivots[row.bit_length()]
            if row:
                pivots[row.bit_length()] = row
                probes.append((z, ell))
                break
        if len(probes) == b*(2*d-1):
            break
    assert len(probes) == b*(2*d-1)
    rng = Random(134)
    transforms = {}
    for ell in sorted(set(val for z, val in probes)):
        def form(a, c):
            return dot(ell, mul(a,c))
        todo, orth = basis[:], []
        while todo:
            u = next((v for v in todo if form(v,v)), None)
            if u is not None:
                todo.remove(u)
                orth.append(u)
                todo = [v ^ (u if form(v,u) else 0) for v in todo]
            else:
                a = todo.pop()
                c = next(v for v in todo if form(a,v))
                todo.remove(c)
                todo = [v ^ (a if form(v,c) else 0) ^ (c if form(v,a) else 0) for v in todo]
                e = orth.pop()
                orth.extend([e^a,e^c,e^a^c])
        assert all(form(u,v) == (i==j) for i,u in enumerate(orth)
                   for j,v in enumerate(orth))
        def recode(u):
            return sum(form(u,w) << i for i,w in enumerate(orth))
        transforms[ell] = tuple(orth)
        for _ in range(20):
            a,c = rng.randrange(1 << b),rng.randrange(1 << b)
            assert dot(recode(a),recode(c)) == form(a,c)
    # For n=2 and r=3, k=1. The short polynomial has degree <2.
    # Take three anchor values and all 16 possible (w,t without bit j).
    def value(v, msg):
        word = 0
        for z, ell in probes:
            elem = v ^ mul(z, msg)
            word = (word << b) | sum(dot(ell,mul(elem,w)) << i
                                      for i,w in enumerate(transforms[ell]))
        return word
    values = [value(v,a) for v in (0,1,73) for a in range(16)]
    diffs = [a ^ c for a,c in combinations(values,2)]
    assert all(diffs)
    assert all(a & c for a,c in combinations(diffs,2))
    print("Short registers:",len(values),"labels,",len(diffs),"pair differences, all intersect")
    print(f"Auxiliary product tests: rank {len(probes)} of {b*(2*d-1)}, all bases orthonormal")

def cuts():
    # A short auxiliary instance. Three selector coordinates, their pair
    # projections and products, and a constant. Check both spectra via
    # the Gram matrix on the side opposite an injective projection.
    words = []
    for t in range(8):
        bits = [t >> i & 1 for i in range(3)]
        data = bits + [1]
        for j in range(3):
            a, b = [bits[i] for i in range(3) if i != j]
            data.extend([a, a ^ b, a*b])
        words.append(sum(z << i for i, z in enumerate(data)))
    full = (1 << len(data)) - 1
    count = 0
    for A in range(full + 1):
        B = full ^ A
        if len({c & A for c in words}) < 8:
            A, B = B, A
        assert len({c & A for c in words}) == 8
        def gram(s):
            g = {}
            for i, j in product(range(8), repeat=2):
                if (words[i] ^ words[j]) & A:
                    continue
                key = words[i] & B, words[j] & B
                g[key] = g.get(key, 0) + s[i] * s[j]
            return g
        assert gram([1]*8) == gram([1]*7+[-1])
        count += 1
    print(f"Auxiliary 13-bit example: {count} oriented cuts, equal opposite-side Gram matrices")


def contraction():
    # Directly enumerate one side of the cube. An odd vertex must receive
    # mutually consistent projections of its three neighbours. Each label
    # consists of t (three bits) and w (one bit), without random symbols.
    even = [s for s in range(8) if s.bit_count() % 2 == 0]
    odd = sorted(set(range(8)) - set(even))
    numerators = [0]*4
    for row in product(range(16), repeat=4):
        labels = dict(zip(even, row))
        for b in odd:
            choices = [labels[b ^ (1 << i)] for i in range(3)]
            merged = (choices[0] & 14) | (choices[1] & 1)
            if any((merged ^ val) & (15 ^ (1 << i)) for i, val in enumerate(choices)):
                break
            labels[b] = merged
        else:
            for f in range(4):
                neg = xsum((f >> (z >> 3)) & 1 for z in labels.values() if z & 7 == 7)
                numerators[f] += 1 - 2*neg
    assert numerators == [128 - 16*f.bit_count() for f in range(4)]
    print("Cube contraction, unnormalised signed counts:", *numerators)


def profiles():
    # For 16 row indices, all subsets up to eight, check when row signs
    # affect a joint moment. A uniform dot product has zero mean except
    # on the zero vector.
    mul = field(4)
    words = [sum(inner(1, 3, z >> 3, z & 7, j, mul) << (32*j) for j in range(3))
             for z in range(16)]
    unequal = []
    counts = [0]*9
    for r in range(1, 9):
        for subset in combinations(range(16), r):
            counts[r] += 1
            if xsum(words[i] for i in subset):
                continue
            values = [xsum((f >> (z >> 3)) & 1 for z in subset if z & 7 == 7)
                      for f in range(4)]
            if len(set(values)) > 1:
                unequal.append(subset)
    assert unequal == [tuple(range(8)),tuple(range(8,16))]
    print(f"Distinct row subsets: {sum(counts[:8])} below order 8, {counts[8]} at 8, {len(unequal)} separating")


if __name__ == "__main__":
    auxiliary()
    inner_check()
    full_blocks(2, 3)
    full_blocks(36, 3)
    profiles()
    cuts()
    contraction()
