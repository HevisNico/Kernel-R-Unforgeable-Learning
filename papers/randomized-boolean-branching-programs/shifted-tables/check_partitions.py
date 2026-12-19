"""Finite checks for Partitions for polynomial tests and Walsh votes.

Run with Python 3.10+ and assertions enabled. The small fields and short
tags test identities, not the asymptotic error guarantees.
"""
from collections import Counter
from itertools import product
from math import comb, isqrt
from random import Random

from check_changes import basis, matvec
from check_repairs import swaps, walsh


def span_size(n, k):
    return sum(comb(n, i) for i in range(min(n, k)+1))


def evaluation_row(x, n, k):
    return sum(1 << m for m in range(1 << n)
               if m.bit_count() <= k and x & m == m)


def tables(n, degree):
    # Gray order for the nonconstant coefficients. Complementary functions
    # have equal absolute discrepancy, and we test both fibers.
    monomials = [sum(1 << x for x in range(1 << n) if x & m == m)
                 for m in range(1, 1 << n) if m.bit_count() <= degree]
    y = 0
    yield y
    for i in range(1, 1 << len(monomials)):
        y ^= monomials[(i & -i).bit_length()-1]
        yield y


def check_exposed_seed():
    # For q=3,5,7 and two payload coordinates, average over the second
    # seed coordinate. Nonzero frequencies have at most two surviving roots.
    total = 0
    for q in (3, 5, 7):
        points = [(a, b, a*b % q, a*a*b % q)
                  for a, b in product(range(q), repeat=2)]
        for u, v, w, z in product(range(q), repeat=4):
            if not (u or v or w or z):
                continue
            hist = Counter((u*a+v*b+w*c+z*d) % q for a, b, c, d in points)
            roots = [a for a in range(q) if (v+w*a+z*a*a) % q == 0]
            assert not (w or z) or len(roots) <= 2
            assert hist == Counter({j: q-len(roots) for j in range(q)}) + Counter(
                {j: q*sum(u*a % q == j for a in roots) for j in range(q)})
            total += 1
    print(f"Exposed seeds: {total} nonzero frequencies over three prime fields")


def inner(u):
    x, y, z = (u >> i & 1 for i in range(3))
    return (x & y) | ((x & z) << 1) | ((y & z) << 2)


def outer(s):
    return s | (((s & 1) & (s >> 1)) << 2)


def graph(tag):
    u, t = tag & 7, tag >> 3
    shift = inner(u)
    s = t ^ (shift & 3)
    return (shift ^ outer(s)) >> 2


def check_graph():
    # Tiny version of the induction. Compute the true discrepancy for
    # every quadratic test on the visible prefix and the payload together.
    raw = {u | ((inner(u) ^ outer(s)) << 3)
           for u, s in product(range(8), range(4))}
    visible = {tag | (graph(tag) << 5) for tag in range(32)}
    assert len(raw) == 32 and raw == visible
    mask = sum(1 << x for x in visible)
    full = (1 << 64)-1
    one = [sum(1 << x for x in points) for points in
           ([outer(s) for s in range(4)], [u | inner(u) << 3 for u in range(8)])]
    biases = []
    for n, support in zip((3, 6), one):
        freq = walsh([(support >> i) & 1 for i in range(1 << n)])
        assert 2*max(map(abs, freq[1:])) == freq[0]
        biases.append(freq[0])
    assert biases == [4, 8]
    peak, count = 0, 0
    for table in tables(6, 2):
        a = (table & mask).bit_count()
        b = table.bit_count()-a
        peak = max(peak, abs(a-b))
        # Character discrepancy is |a-b|/32. Under either nonempty
        # level set the relative error at both outputs is |a-b|/size.
        for size in (a+b, 64-a-b):
            if size:
                assert abs(a-b) <= size
        count += 1
    assert peak < 32
    # Directly check Jensen, the derivative degree drop and the Parseval
    # estimate on the final block. All expectations use integer scaling.
    # H8 is eight times the discrepancy for a fixed inner seed and shift.
    sample = Random(23)
    mons = [sum(1 << x for x in range(64) if x & m == m)
            for m in range(64) if m.bit_count() <= 2]
    for _ in range(512):
        table = 0
        for mon in mons:
            if sample.getrandbits(1):
                table ^= mon
        hsum = sqsum = unif = 0
        for u in range(8):
            signs = [1-2*((table >> (u | z << 3)) & 1) for z in range(8)]
            h8 = [2*sum(signs[z ^ outer(i)] for i in range(4))-sum(signs)
                  for z in range(8)]
            assert sum(v*v for v in h8) <= 8*8**2//4
            hsum += h8[inner(u)]
            sqsum += h8[inner(u)]**2
            unif += sum(v*v for v in h8)
        assert hsum**2 <= 8*sqsum
        assert hsum == -2*(2*(table & mask).bit_count()-table.bit_count())
        assert unif <= 64*8**2//4
        for offset in range(8):
            derivative = sum((((table >> x) ^ (table >> (x ^ (offset << 3))))
                              & 1) << x for x in range(64))
            assert degree(derivative, 6) <= 1

    # Check the relative output formula on intersections of equations.
    rng = Random(109)
    samples = list(tables(6, 1))
    for _ in range(256):
        polynomials = [rng.choice(samples) ^ rng.getrandbits(1)*full
                       for _ in range(3)]
        zeros = full ^ (polynomials[0] | polynomials[1] | polynomials[2])
        size = zeros.bit_count()
        if not size:
            continue
        imbalance = 2*(zeros & mask).bit_count()-size
        assert abs(imbalance) <= peak
        for bit in (0, 1):
            value = (zeros & (mask if not bit else full ^ mask)).bit_count()
            assert 2*value-size == (-1)**bit*imbalance
    print(f"Visible prefix: {count} quadratics modulo constants on six bits, "
          f"maximum character discrepancy {peak}/32")
    print("Induction: 512 second moments and 4096 polynomial differences")


def degree(table, n):
    coeff = [(table >> x) & 1 for x in range(1 << n)]
    for i in range(n):
        for x in range(1 << n):
            if x >> i & 1:
                coeff[x] ^= coeff[x ^ (1 << i)]
    return max((x.bit_count() for x, a in enumerate(coeff) if a), default=-1)


def check_ranks():
    # Test the numerical inequality for every nonempty support on four
    # bits, with and without arbitrary modifications from a fixed mask.
    n = 4
    rows = [[evaluation_row(x, n, k) for x in range(16)] for k in range(3)]
    deg = [degree(table, n) for table in range(1 << 16)]
    changed = 0x1260
    costs = [len(basis(v[x] for x in range(16) if changed >> x & 1))
             for v in rows]
    cases = 0
    for table in range(1, 1 << 16):
        m = table.bit_count()
        l = max(1, (m-1).bit_length()+1)
        for k, v in enumerate(rows):
            rank = len(basis(v[x] for x in range(16) if table >> x & 1))
            for mask, cost in ((0, 0), (changed, costs[k])):
                bound = cost+span_size(l, deg[table ^ mask]+k-n+l)
                assert ((1 << l)-m+1)*rank <= (1 << l)*bound
                cases += 1
    print(f"Isolation bound: {cases} rank comparisons over all nonempty "
          "four-bit supports")


def check_pushforward():
    # Coordinates of the fiber sums for every linear map 4 -> 3.
    # This includes singular matrices and maps with empty fibers.
    v = [evaluation_row(x, 4, 1) for x in range(16)]
    g = 0x6996  # odd parity on four variables
    support = [x for x in range(16) if g >> x & 1]
    best = 0
    count = 0
    for matrix in product(range(16), repeat=3):
        packed = [0]*8
        buckets = Counter()
        for x in support:
            y = matvec(matrix, x)
            packed[y] ^= v[x]
            buckets[y] += 1
        for bit in (0, 1, 2, 4, 8):
            column = sum((p >> bit & 1) << i for i, p in enumerate(packed))
            assert degree(column, 3) <= 1
        isolated = [v[x] for x in support if buckets[matvec(matrix, x)] == 1]
        assert len(basis(isolated)) <= len(basis(packed)) <= 4
        best = max(best, len(isolated))
        count += 1
    assert best == 8
    print(f"Fiber sums: {count} linear maps from four bits to three, "
          f"up to {best} isolated points")


def check_scale():
    # alpha=1/2, A0=b=1. Use integer powers to select the radius,
    # including both sides of the short-input cutoff.
    short = long = 0
    radii = set()
    for logsize in range(10, 81):
        s = 1 << logsize
        for n in (logsize**2-1, logsize**2, logsize**2+1, 2*s):
            if n < logsize**2:
                h = logsize-1
                assert (1 << h) <= s
                short += 1
                continue
            h = isqrt(n)
            target = s**17  # K=17 works for p=1
            k = 1
            while n**k < target:
                k += 1
            radii.add(k)
            assert target <= n**k < n*target
            t = (1+n//k).bit_length()-1
            m = (1 << t)-1
            assert k*m <= n < k*(2*m+1) and t >= 1
            volume = (m+1)**k
            assert n**k <= volume*(2*k)**k
            assert volume <= n**(2*k) < (n*target)**2
            a = 1
            while n**a <= s:
                a += 1
            assert (h+2)**(a+1) <= 4*s**3
            cap = (h+2)**(a+1)*span_size(max(h+1, k), k)
            assert span_size(h+1, k+a+1) <= cap
            long += 1
    assert len(radii) > 1
    print(f"Variable radii: {short} short and {long} long cases, "
          f"{len(radii)} distinct radii")


def check_curve():
    # Exponents 1,3,9 separate all monomials of total degree at most two.
    q, step = 101, 37
    exps = [a+3*b+9*c for a, b, c in product(range(3), repeat=3)
            if a+b+c <= 2]
    assert len(set(exps)) == len(exps) == 10
    blocks = [range(0, step), range(step, q)]
    seen = set()
    for block, y, z in product(blocks, range(3), range(3)):
        for t in block:
            point = (t, (pow(t, 3, q)+y) % q, (pow(t, 9, q)+z) % q)
            assert point not in seen
            seen.add(point)
            assert (point[1]-pow(t, 3, q)) % q == y
            assert (point[2]-pow(t, 9, q)) % q == z
    assert len(seen) == q*9
    print(f"Large-field curve: {len(seen)} indexed points in 18 parts over GF(101)")


def correct(word):
    syndrome = 0
    for j in range(3):
        if word >> j & 1:
            syndrome ^= j+1
    return word ^ (1 << (syndrome-1) if syndrome else 0)


def check_composition():
    # A tag of five bits, one payload bit and two Hamming blocks of
    # length three. Reuse the graph output in several coordinates.
    ball = (0, 1, 2, 4)
    seen = set()
    ranks = []
    for y, a, b in product(range(2), (0, 7), (0, 7)):
        h = [((a ^ i) << 1) | ((b ^ j) << 4)
             for i, j in product(ball, repeat=2)]
        rank = len(basis(evaluation_row(z >> 1, 6, 2) for z in h))
        assert rank == 16
        ranks.append(rank)
        cell = []
        for tag, z in product(range(32), h):
            payload = y ^ z ^ (0b1010111*graph(tag))
            x = tag | (payload << 5)
            assert x not in seen
            seen.add(x)
            cell.append(x)
            decoded = (x >> 5) ^ (0b1010111*graph(x & 31))
            assert (decoded & 1, correct(decoded >> 1 & 7),
                    correct(decoded >> 4)) == (y, a, b)
        # Simulate the final vote from observed counts with some bad words.
        bad = {x for x in cell if x % 9 == 0}
        assert 5*len(bad) < len(cell)
        copies = swaps(cell, bad)
        for x in cell:
            if x:
                votes = sum(91 for f in copies if f[x] not in bad)
                assert votes > 180
    assert len(seen) == 4096
    print(f"Combined partition: {len(ranks)} parts covering {len(seen)} words "
          "once, all nonzero inputs repaired")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    check_exposed_seed()
    check_graph()
    check_ranks()
    check_pushforward()
    check_scale()
    check_curve()
    check_composition()
