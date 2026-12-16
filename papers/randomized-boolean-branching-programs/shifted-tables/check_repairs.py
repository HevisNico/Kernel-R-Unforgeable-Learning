"""Finite checks for Reversible corrections for Walsh votes.

Run with Python 3.10+ and assertions enabled. All arithmetic in the
partition tests is integral, with the conditional estimates rescaled
at each step. The small tag widths exercise the local rule directly.
"""
from collections import Counter
from itertools import combinations, product
from random import Random

from check_changes import basis, dot, matvec
from check_square import mul


def walsh(values):
    out = list(values)
    step = 1
    while step < len(out):
        for start in range(0, len(out), 2*step):
            for i in range(start, start+step):
                out[i], out[i+step] = out[i]+out[i+step], out[i]-out[i+step]
        step *= 2
    return out


def affine_parts(values, q, noise):
    """Build every part of a toy cube and check its triangular inverse."""
    n = len(values)
    k = 1 << q
    height = max(values)
    assert n & (n-1) == 0 and k <= n
    # Low bits give t. At depth i the next y bit is bit q+i.
    sums = [list(values)]
    while len(sums[-1]) > k:
        v = sums[-1]
        m = len(v)//2
        sums.append([v[j]+v[j+m] for j in range(m)])
    sums.reverse()
    depth = len(sums)-1
    rows = {}
    parts = {}

    def visit(prefix, i, z):
        if i == depth:
            parts[z] = prefix
            return
        step = k << i
        size = n//(2*step)
        signed = []
        estimated = []
        for v in prefix:
            a = sums[i+1][v]
            b = sums[i+1][v+step]
            signed.append(a-b)

            def estimate(value, index):
                offset = noise*size*(1 if dot(index, 13) else -1)
                return max(0, min(16*height*size, 16*value+offset))

            estimated.append(estimate(a, v)-estimate(b, v+step))

        spectrum = walsh(estimated)
        assert sum(x*x for x in spectrum) == k*sum(x*x for x in estimated)
        row = min(range(k), key=lambda r: abs(spectrum[r]))
        rows[i, z] = row
        exact = sum((-1)**dot(row, t)*a for t, a in enumerate(signed))
        # Bound the true change by M/sqrt(K) + noise/16.
        excess = max(0, 16*abs(exact)-2*noise*k*size)
        assert excess**2 <= k*(32*size*height)**2
        for bit in (0, 1):
            child = [v + step*(bit ^ dot(t, row)) for t, v in enumerate(prefix)]
            assert 2*sum(sums[i+1][v] for v in child) == (
                sum(sums[i][v] for v in prefix)+(-1)**bit*exact)
            visit(child, i+1, z+(bit << i))

    visit(list(range(k)), 0, 0)
    assert sorted(x for cell in parts.values() for x in cell) == list(range(n))
    for label, cell in parts.items():
        assert len(basis(x ^ cell[0] for x in cell)) == q
        for tag, x in enumerate(cell):
            t = x & (k-1)
            assert t == tag
            z = 0
            for i in range(depth):
                bit = ((x >> (q+i)) & 1) ^ dot(t, rows[i, z])
                z |= bit << i
            assert z == label
    return parts


def check_partitions():
    total = 0
    for table, q, noise in product(range(256), (1, 2, 3), (0, 1)):
        values = [(table >> j) & 1 for j in range(8)]
        total += len(affine_parts(values, q, noise))
    rng = Random(109)
    for _ in range(12):
        costs = [rng.randrange(18) for _ in range(256)]
        total += len(affine_parts(costs, 4, 1))
    print(f"Affine parts: {total} inverse checks at the cell level, "
          "including noisy estimates")


def swaps(points, bad):
    errors = [x for x in points if x and x in bad]
    good = [x for x in points if x and x not in bad]
    b = len(errors)
    assert len(good) >= 2*b
    copies = [dict(zip(points, points)) for _ in range(3)]
    for i, x in enumerate(errors):
        for j, y in enumerate((good[i], good[i+b]), 1):
            copies[j][x] = y
            copies[j][y] = x
    for f in copies:
        assert all(f[f[x]] == x for x in points)
        assert 0 not in points or f[0] == 0
    assert all(sum(f[x] in bad for f in copies) <= 1 for x in points if x)
    return copies


def check_swaps():
    total = 0
    for prefix in (0, 16):
        points = list(range(prefix, prefix+16))
        for size in range(5):
            for errors in combinations(points, size):
                swaps(points, set(errors))
                total += 1
    # A full half of a nonzero fiber contributes 12 errors in 8 slots.
    assert 3*4 > 8
    # A plane and its image under any linear permutation on 3 bits intersect.
    plane = {1, 2, 3}
    count = 0
    for rows in product(range(8), repeat=3):
        if len(basis(rows)) == 3:
            assert plane & {matvec(rows, v) for v in plane}
            count += 1
    assert count == 168
    print(f"Two swaps: {total} sparse sets on two fibers, "
          f"{count} linear permutations tested against a plane")


def check_pairs():
    # The cosets (a,b,a+b+c) are pairwise uniform but never jointly uniform.
    # Each block holds two one-bit heads and one common tail.
    cases = 0
    for c in range(8):
        triples = [(a, b, a ^ b ^ c) for a, b in product(range(8), repeat=2)]
        assert len(set(triples)) == 64 < 8**3
        for j, k in combinations(range(3), 2):
            assert len({(t[j], t[k]) for t in triples}) == 64
        for table, p in product(range(16), range(2)):
            scores = []
            for block in range(8):
                v, w, z = block & 1, (block >> 1) & 1, block >> 2
                first = (table >> (2*z+v)) & 1
                second = (table >> (2*z+w)) & 1
                scores.append(first*second*(-1)**(p*(v ^ w)))
            law = Counter(sum(scores[j] for j in t) for t in triples)
            mean8 = sum(scores)
            var64 = 8*sum(a*a for a in scores)-mean8**2
            assert sum((8*y-3*mean8)**2*n for y, n in law.items()) == 64*3*var64
            cases += 1
    print(f"Pairwise samples: {cases} conditional score variances on eight cosets")


def check_template():
    # Four groups with four choices each. The 32 positions are indexed by
    # five bits. Each selected bit has degree at most two in the position.
    maps = [(1, 2), (4, 8), (16, 1), (2, 8)]
    patterns = [tuple(matvec(rows, u) for rows in maps) for u in range(32)]
    assert len(set(patterns)) == 32
    # For each group, pack all 32 tail positions into a single integer.
    blocks = [[sum(((seed >> pat[g]) & 1) << i for i, pat in enumerate(patterns))
               for seed in range(16)] for g in range(4)]
    for g, seed, shift in product(range(4), range(16), range(4)):
        moved = sum(((seed >> (pat[g] ^ shift)) & 1) << i
                    for i, pat in enumerate(patterns))
        permuted = sum(((seed >> (j ^ shift)) & 1) << j for j in range(4))
        assert moved == blocks[g][permuted]

    # In GF(4) with t^2=t+1, the square of a0+a1*t is (a0+a1)+a1*t.
    # The cube is the nonzero indicator. Cross-check field arithmetic.
    for a in range(4):
        sq = mul(a, a, 0b111)
        assert sq == a ^ (a >> 1)
        assert mul(a, sq, 0b111) == int(a != 0)
    boundary = 0
    for a0, a1, b0, b1 in product(*blocks):
        tails = [b0, (a0 & b0) ^ (a1 & b1),
                 ((a0 ^ a1) & b0) ^ (a1 & b1)]
        assert all(t.bit_count() % 2 == 0 for t in tails)
        boundary += ((a0 | a1) & b0).bit_count() & 1
    assert boundary
    print("Tail parity over GF(4): all 65536 seeds pass at exponents 0, 1, 2, "
          f"and {boundary} fail at exponent 3")


def check_degree():
    # Truth tables with zero constant term on four variables.
    points = range(16)
    monomials = [sum(1 << x for x in points if x & m == m)
                 for m in points if 1 <= m.bit_count() <= 2]
    quadratic = [0]
    for m in monomials:
        quadratic += [value ^ m for value in quadratic]
    linear = [sum(dot(a, x) << x for x in points) for a in points]
    for f, g in product(linear, quadratic):
        count = 16-(f | g).bit_count()
        assert count >= 2 and count % 2 == 0
    # Two degree-two equations can have zero as the sole common root.
    left = sum(int(bool(x & 3)) << x for x in points)
    right = sum(int(bool(x & 12)) << x for x in points)
    assert left in quadratic and right in quadratic
    assert 16-(left | right).bit_count() == 1
    print(f"Common zeros: {len(linear)*len(quadratic)} pairs below degree sum "
          "four and a sharp boundary example")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    check_partitions()
    check_swaps()
    check_pairs()
    check_template()
    check_degree()
