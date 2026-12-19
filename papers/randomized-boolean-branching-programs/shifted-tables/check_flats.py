"""Finite checks for Quantified derandomization for parities of affine subspaces.

The selector uses only oracle calls. Exponential truth tables below are for
testing it and the bounds on small examples, never for finding a radius.
"""
from collections import Counter
from functools import reduce
from itertools import combinations, combinations_with_replacement
from math import comb, isqrt
from operator import xor
from random import Random

from check_square import mul


def volume(n, k):
    return sum(comb(n, j) for j in range(k + 1))


def ball(n, k):
    for j in range(k + 1):
        for support in combinations(range(n), j):
            yield sum(1 << i for i in support)


def radius(n, h, m, factor=2):
    """First radius satisfying (2), or n for the exhaustive fallback."""
    for k in range(n - h + 1):
        if factor * m * volume(h + k - 1, k) < volume(n, k):
            return k
    return n


def select(n, m, circuit):
    """Label 0 vs labels 1,2. The indicator of label 0 has <=m affine terms."""
    assert n >= 2
    k = radius(n, isqrt(n), m)
    zeros = sum(circuit(x) == 0 for x in ball(n, k))
    return 1 if 2 * zeros >= volume(n, k) else 0


def mask(points):
    return sum(1 << x for x in points)


def indices(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low


def reduce_row(row, basis):
    while row and (i := row.bit_length() - 1) in basis:
        row ^= basis[i]
    return row


def echelon(rows):
    basis = {}
    for row in rows:
        rem = reduce_row(row, basis)
        if rem:
            basis[rem.bit_length() - 1] = rem
    return basis


def evaluations(n, k):
    terms = list(ball(n, k))
    rows = [mask(i for i, t in enumerate(terms) if x & t == t)
            for x in range(1 << n)]
    assert len(echelon(rows[x] for x in terms)) == volume(n, k)
    return rows


def check_transfer():
    # For any E and p, the smallest possible U is their disagreement set.
    # Testing that U suffices by monotonicity of the evaluation span.
    n = 3
    count = outside = 0
    for h in range(1, n + 1):
        for k in range(n - h + 1):
            rows = evaluations(n, k)
            polys = [0]
            for t in ball(n, n - h - k):
                term = mask(x for x in range(1 << n) if x & t == t)
                polys += [p ^ term for p in polys]
            for e in ball(1 << n, (1 << h) - 1):
                for p in polys:
                    u = p ^ e
                    basis = echelon(rows[x] for x in indices(u))
                    assert all(not reduce_row(rows[x], basis) for x in indices(e))
                    count += 1
                    outside += bool(e & ~u)
    assert outside
    print(f"Transfer on 3 bits: {count} cases, {outside} with E not contained in U")


def span(points):
    first, *rest = points
    space = {first}
    for x in rest:
        space |= {v ^ first ^ x for v in space}
    return space


def check_pairs():
    n = 4
    domain = range(1 << n)
    # Generate every affine flat from all affine bases, plus the empty set.
    flats = {0: -1}
    for d in range(n + 1):
        for pts in combinations(domain, d + 1):
            s = span(pts)
            if len(s) == 1 << d:
                flats[mask(s)] = d
    assert len(flats) == 308
    total = strict = 0
    full = mask(domain)
    for k in range(n):
        rows = evaluations(n, k)
        hits = mask(ball(n, k))
        ranks = {f: len(echelon(rows[x] for x in indices(f))) for f in flats}
        assert all(ranks[f] == volume(d, k) for f, d in flats.items() if f)
        for h in range(1, n - k + 1):
            small = {f: f if dim < h + k else 0 for f, dim in flats.items()}
            for a, b in combinations_with_replacement(flats, 2):
                e = a ^ b
                if e.bit_count() > len(domain) // 2:
                    e ^= full
                if e.bit_count() >= 1 << h:
                    continue
                u = small[a] | small[b]
                basis = echelon(rows[x] for x in indices(u))
                assert all(not reduce_row(rows[x], basis) for x in indices(e))
                assert (hits & e).bit_count() <= len(basis) <= ranks[small[a]] + ranks[small[b]]
                total += 1
                strict += bool(e & ~u)
    assert strict
    print(f"Affine pairs on 4 bits: {len(flats)-1} flats plus empty, {total} "
          f"admissible tests, {strict} with exceptions beyond the small flats")


def check_selection():
    n, m = 12, 5
    h = isqrt(n)
    k = radius(n, h, m)
    assert k == 3 and volume(n, k) == 299
    # A 6-flat minus three pieces of dimensions 5,4,3 and one of dimension 2.
    # The four surviving points can all lie outside U.
    domain = range(1 << n)
    rows = evaluations(n, k)
    rng = Random(109)
    tested = 0
    full = mask(domain)
    for trial in range(8):
        while True:
            columns = rng.sample(range(1, 1 << n), 6)
            if len(echelon(columns)) == 6:
                break
        offset = 0 if not trial else rng.choice(domain)
        image = [reduce(xor, (columns[i] for i in indices(x)), offset)
                 for x in range(64)]
        flats = [mask(image)] + [mask(image[1 << j:1 << (j + 1)]) for j in range(2, 6)]
        assert reduce(xor, flats) == mask(image[:4])
        # Solve q=0 on the small flats using only low-weight parameters.
        constraints = [rows[image[(1 << j) | t]] for j in range(2, 6)
                       for t in ball(j, k)]
        basis = echelon(constraints)
        pivot = next(i for i in range(volume(n, k)) if i not in basis)
        q = 1 << pivot
        for i in sorted(basis):
            q |= ((basis[i] & q).bit_count() & 1) << i
        assert all((rows[x] & q).bit_count() % 2 == 0 for x in image[4:])
        seed = next(x for x in ball(n, k) if (rows[x] & q).bit_count() % 2)
        for coeffs in range(1 << m):
            parity = reduce(xor, (flats[j] for j in indices(coeffs)), 0)
            for e in (parity, full ^ parity):
                support = e.bit_count() if (e >> seed) & 1 else len(domain) - e.bit_count()
                assert support >= 1 << h

                def circuit(x):
                    return 0 if (e >> x) & 1 else 1 + (x.bit_count() % 2)

                result = select(n, m, circuit)
                assert sum(circuit(x) != result for x in domain) >= 1 << h
                tested += 1
    print(f"Selection and common point on {n} bits: {tested} cases, "
          f"radius {k}, {volume(n, k)} queries per selector call")

def check_blocks():
    n, h, k = 40, 20, 2
    d = h // (2 * k)
    blocks = [range(i, min(i + d, n)) for i in range(0, n, d)]
    union = set()
    parity = set()
    used = []
    for s in reversed(list(ball(len(blocks), k))):
        flat = {0}
        for j in indices(s):
            for i in blocks[j]:
                flat |= {x | (1 << i) for x in flat}
        union |= flat
        if sum(t & s == s for t in used) % 2 == 0:
            parity ^= flat
            used.append(s)
    assert set(ball(n, k)) <= union == parity
    assert len(union) < 1 << h and len(used) <= volume(len(blocks), k)
    print(f"Block example on {n} bits: {len(used)} terms, {len(union)} ones "
          f"covering all {volume(n, k)} queries")


def check_queries():
    n, m, h = 9, 8, 7
    a = h - (m - 1).bit_length()
    rng = Random(109)

    def partition(points):
        if len(points) <= a:
            return [span(points)]
        for t in range(1, 1 << n):
            left = {x for x in points if (t & x).bit_count() % 2}
            if len(points) < 4 * len(left) < 3 * len(points):
                return partition(left) + partition(points - left)
        raise AssertionError("no balanced split")

    for _ in range(128):
        queries = set(rng.sample(range(1 << n), m * a // 4))
        cells = partition(queries)
        assert len(cells) <= m and all(len(c) <= 1 << (a - 1) for c in cells)
        union = set.union(*cells)
        assert queries <= union and len(union) == sum(map(len, cells)) < 1 << h
    print(f"Evaluation lower bound on {n} bits: 128 sets of {m*a//4} queries")


def check_hash():
    # The independent shift only permutes the bins. Count occupied bins
    # before the field masks, for every matrix (no shift needed).
    n, k = 8, 2
    d = (n - 1).bit_length()
    ell = (1000 * comb(k + 1, 2) - 1).bit_length()
    size = 1 << (d + ell - 1)
    votes = [0] * (1 << n)
    collisions = [0] * n
    for a in range(size):
        columns = [(a >> (d - 1 - j)) & ((1 << ell) - 1) for j in range(d)]
        bins = [reduce(xor, (columns[j] for j in indices(z)), 0) for z in range(n)]
        for z, b in enumerate(bins):
            collisions[z] += b == 0
        occupied = [0] * (1 << n)
        for x in range(1 << n):
            if x:
                bit = x & -x
                occupied[x] = occupied[x ^ bit] | (1 << bins[bit.bit_length() - 1])
            votes[x] += occupied[x].bit_count() <= k
    assert collisions[1:] == [size >> ell] * (n - 1)
    assert all(v == size for x, v in enumerate(votes) if x.bit_count() <= k)
    wrong = max(v for x, v in enumerate(votes) if x.bit_count() > k)
    assert 1000 * wrong <= size
    print(f"Toeplitz occupancy on {n} bits: all {size} maps and {len(votes)} inputs, "
          f"worst outside error {wrong}/{size}")


def check_prefix_rank():
    # Toy field and smaller bins to exhaust every a. The bound being tested
    # here is (2^r - 1)(ns - 1) bad a's for r occupied output bits.
    n, s, q, field = 4, 2, 2, 256
    powers = []
    for a in range(field):
        p = [1]
        for _ in range(n * s - 1):
            p.append(mul(p[-1], a, 0x11B))
        powers.append(p)
    tested = worst = 0
    for assignment in range(q**n):
        for x in range(1, 1 << n):
            blocks = [tuple(indices(x & group)) for group in (assignment, ~assignment)
                      if x & group]
            r = s * len(blocks)
            losses = 0
            good = None
            for p in powers:
                rows = [reduce(xor, (p[s*i+t] for i in block))
                        for block in blocks for t in range(s)]
                if len(echelon(rows)) != r:
                    losses += 1
                else:
                    good = rows
            assert losses <= ((1 << r) - 1) * (n*s - 1)
            assert good is not None
            outputs = Counter(tuple((b & y).bit_count() & 1 for y in good)
                              for b in range(field))
            assert len(outputs) == 1 << r and max(outputs.values()) == field >> r
            tested += field
            worst = max(worst, losses)
    print(f"Prefix rank in GF({field}): {tested} cases, "
          f"worst loss {worst}/{field} over evaluation points")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    check_transfer()
    check_pairs()
    check_selection()
    check_blocks()
    check_queries()
    check_hash()
    check_prefix_rank()
