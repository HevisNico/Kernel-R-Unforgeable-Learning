#!/usr/bin/env python3
"""Finite checks for A5_high_rank_votes.md, with Python 3.10+ and assertions.

All calculations below use exact integers. The Walsh transform from the
companion checker is unnormalised. Run this file alongside that checker.
"""
from collections import Counter
from itertools import combinations, product

from check_dense_rank_scales import (
    dot, polar, qsign, rank, restrict_matrix, rref_subspaces, walsh,
)


def test_program():
    identity = tuple(range(5))
    a = (0, 1, 3, 4, 2)
    b = (0, 2, 1, 4, 3)
    t = (0, 3, 4, 1, 2)

    def mul(p, q):
        return tuple(p[i] for i in q)

    def inv(p):
        return tuple(p.index(i) for i in identity)

    def evaluate(word):
        result = identity
        for g in word:
            result = mul(result, g)
        return result

    table = {}
    for u, v, w in product(range(2), repeat=3):
        p, q, r = (g if bit else identity for g, bit in ((a, u), (b, v), (a, w)))
        first = [p, q, inv(p), inv(q)]
        assert evaluate(first) == ((0, 4, 3, 2, 1) if u*v else identity)
        word = first + [r] + [inv(g) for g in reversed(first)] + [inv(r)]
        assert len(word) == 10
        table[u, v, w] = evaluate(word)
        assert table[u, v, w] == (t if u*v*w else identity)

    count = 0
    for bits in product(range(2), repeat=12):
        x, y, z, c = (bits[j:j+3] for j in range(0, 12, 3))
        triples = list(zip(x, y, z))
        triples += [(x[i], x[j], bit) for (i, j), bit in zip(combinations(range(3), 2), c)]
        parity = sum(u*v*w for u, v, w in triples) % 2
        assert evaluate([table[row] for row in triples]) == (t if parity else identity)
        count += 1
    return count


def parity(x):
    return x.bit_count() & 1


def test_selectors():
    # One bit per (y,z) in the truth tables. For a basis of a b-space D,
    # check all affine shifts to D* including every coset constant.
    n = 3
    count = 0
    cases = 1 << (2*n)
    mask = (1 << cases) - 1
    linear = [sum(parity(s & x) << x for x in range(cases)) for s in range(cases)]
    # Distinct constant and linear parts give 128 distinct functions.
    affine = linear + [mask ^ t for t in linear]
    assert len(set(affine)) == 128
    yz = [sum(parity(w & x & (x >> n)) << x for x in range(cases))
          for w in range(1 << n)]
    for b in range(n + 1):
        for basis in rref_subspaces(n, b):
            choices = [[mask ^ yz[w] ^ t for t in affine] for w in basis]
            maximum = 0
            for row in product(*choices):
                good = mask
                for bitset in row:
                    good &= bitset
                maximum = max(maximum, good.bit_count())
                count += 1
            assert maximum * 4**b <= cases * 3**b
            if all(w.bit_count() == 1 for w in basis):
                assert maximum * 4**b == cases * 3**b
    return count


def act(matrix, x):
    return sum(parity(r & x) << j for j, r in enumerate(matrix))


def span(basis):
    vectors = [0]
    for v in basis:
        vectors += [w ^ v for w in vectors]
    return vectors


def independent(vectors):
    basis = []
    for v in vectors:
        if rank(basis + [v]) > len(basis):
            basis.append(v)
    return basis


def test_isotropy():
    n = 4
    edges = [sum(1 << j for j in pair) for pair in combinations(range(n), 2)]
    checks = singular = 0
    for pattern in range(1 << len(edges)):
        mat = polar([e for j, e in enumerate(edges) if pattern >> j & 1], n)
        lift = {act(mat, x): x for x in range(1 << n)}
        for b in range(1, n//2 + 1):
            for d in rref_subspaces(n, b):
                if not all(w in lift for w in d):
                    continue
                if any(parity(lift[w] & u) for w in d for u in d):
                    continue
                u = independent(x for x in range(1 << n) if not any(parity(w & x) for w in d))
                assert len(u) == n - b
                radical = {x for x in span(u) if all(not parity(act(mat, x) & v) for v in u)}
                assert radical == {x for x in range(1 << n) if act(mat, x) in span(d)}
                assert len(radical) == 1 << (n - rank(mat) + b)
                assert rank(restrict_matrix(mat, u)) == rank(mat) - 2*b
                checks += 1
                singular += rank(mat) < n
    assert singular > 0
    return checks, singular

def test_removing_frequencies():
    count = 0
    size = 8
    alpha = 5
    for absolute in product((1, 2, 7), repeat=size):
        f = [v * (-1)**parity(alpha & x) for x, v in enumerate(absolute)]
        for w in ((), (3,), (0, 3, 6)):
            u = [sum((-1)**parity(x & a) * (1 << (30*a)) for a in w)
                 for x in range(size)]
            high = [v - z for v, z in zip(f, u)]
            coeff = walsh(high)
            assert coeff[alpha] == sum(absolute)
            # residual is size times the high part minus its projection.
            residual = walsh([0 if a in w else t for a, t in enumerate(coeff)])
            assert dot(residual, u) == 0
            assert dot(residual, residual) == size * dot(residual, f)
            peak = max(map(abs, coeff))
            assert size * dot(high, high) <= (
                size * max(map(abs, high)) * peak + 2 * len(w) * peak**2)
            count += 1
    return count


def test_separating_function():
    # Build a strictly signed function orthogonal to the entire score
    # dictionary, including a lower-rank part with overlapping support.
    n = 12
    size = 1 << n
    alpha = 1 << (n - 1)
    low_edges = [[], [3], [6], [3, 6]]
    high_edges = [[3 << (2*i) for i in range(n//2)],
                  [3 << (2*i + 1) for i in range(n//2 - 1)] + [alpha | 1]]
    assert all(rank(polar(edges, n)) == n for edges in high_edges)
    assert rank(polar(high_edges[0] + high_edges[1], n)) >= 8
    low = [[qsign(edges, x) for x in range(size)] for edges in low_edges]
    high = [[qsign(edges, x) for x in range(size)] for edges in high_edges]
    target = [(-1)**parity(alpha & x) for x in range(size)]
    support = {a for term in low for a, c in enumerate(walsh(term)) if c}
    assert alpha not in support
    assert len(support) < sum(1 << rank(polar(edges, n)) for edges in low_edges)
    assert all(all(walsh(term)) for term in high)
    # Theorem 4 with p=2, l=4, b=10, a=r=0, h=4.
    assert 4*3**10 < 4**10 and 4*2**4 + 32 < 2**10
    u, v = [walsh([0 if j in support else c for j, c in enumerate(walsh(term))])
            for term in high]
    aa, ab, bb = dot(u, u), dot(u, v), dot(v, v)
    det = aa*bb - ab*ab
    assert det > 0
    tu, tv = dot(target, u), dot(target, v)
    cu, cv = bb*tu - ab*tv, aa*tv - ab*tu
    witness = [det*t - cu*x - cv*y for t, x, y in zip(target, u, v)]
    assert all(a*b > 0 for a, b in zip(witness, target))
    assert all(dot(witness, term) == 0 for term in low + high)
    return size, len(support)


def test_radical_counts():
    # Enumerate maps from a k-space to a four-dimensional paired space.
    checks = 0
    for k in range(1, 5):
        histogram = Counter()
        for cols in product(range(16), repeat=k):
            dual = [((a & 5) << 1) | ((a & 10) >> 1) for a in cols]
            mat = [sum(parity(w & u) << i for i, u in enumerate(cols)) for w in dual]
            histogram[1 << (k-rank(mat))] += 1
        total = sum(histogram.values())
        observed = sum(sz*num for sz, num in histogram.items())
        scale = 16 * (1 << (k-1))
        assert (observed-total)*scale == total*((1 << k)-1)*((1 << (k-1)) + 15)
        checks += total
    return checks


def test_quotient():
    # For every ordered pair of alternating forms on four bits, compare
    # actual Walsh support intersections under all relative translations
    # with the quotient dimension in (8).
    n = 4
    edges = [sum(1 << j for j in pair) for pair in combinations(range(n), 2)]
    forms = []
    for pattern in range(1 << len(edges)):
        active = [e for j, e in enumerate(edges) if pattern >> j & 1]
        m = polar(active, n)
        coeff = walsh([qsign(active, x) for x in range(1 << n)])
        s = {i for i, t in enumerate(coeff) if t}
        forms.append((m, s))
    count = 0
    for low, w in forms:
        for centre, s in forms:
            delta = rank(low + centre) - rank(low)
            assert delta >= rank(centre) - rank(low)
            intersections = [sum((x ^ a) in w for x in s) for a in range(1 << n)]
            assert all((num << delta) in (0, len(s)) for num in intersections)
            assert (max(intersections) << delta) == len(s)
            count += len(intersections)
    return count


def test_coset_average():
    # For N=3 use every homogeneous quadratic, direction V and fixed
    # quadratic correction on V (including its linear part). Compare
    # the exact squared complex correlation against rho^k in Q(sqrt(3)).
    n = 3
    edges = [3, 5, 6]
    checks = 0
    for k in range(n + 1):
        m = 1 << k
        a, b = 1, 0
        for _ in range(k):
            a, b = 2*a + 3*b, a + 2*b
        monomials = [1 << i for i in range(k)] + [e for e in edges if e < m]
        corrections = [[qsign([e for j, e in enumerate(monomials) if pattern >> j & 1], x)
                        for x in range(m)] for pattern in range(1 << len(monomials))]
        for basis in rref_subspaces(n, k):
            vectors = span(basis)
            for pattern in range(8):
                active = [e for j, e in enumerate(edges) if pattern >> j & 1]
                for signs in corrections:
                    total = 0
                    for x0 in range(1 << n):
                        bins = [0, 0, 0]
                        for v, sign in zip(vectors, signs):
                            x = x0 ^ v
                            bins[x.bit_count() % 3] += sign * qsign(active, x)
                        c, d, e = bins
                        total += c*c + d*d + e*e - c*d - c*e - d*e
                    # total / (2^n * 4^k) <= (a + b sqrt(3)) / 4^k
                    gap = total - (a << n)
                    assert gap <= 0 or gap**2 <= 3 * (b << n)**2
                    checks += 1
    return checks


def test_whole_cosets():
    # Coordinates are four u bits followed by four v bits. The normalized
    # projection onto a union of cosets is checked two ways, with all
    # necessary scale factors cleared. Include complete cancellation.
    checked = vanished = 0
    size = 256
    for s in range(4):
        pairs = [3 << (2*i) for i in range(2) if s >> i & 1]
        for mu, nu in product((0, 3, 5, 15), repeat=2):
            core = [qsign([3, 12], u, mu) for u in range(16)]
            tail = [qsign(pairs, v, nu) for v in range(16)]
            term = [core[x & 15] * tail[x >> 4] for x in range(size)]
            spectrum = walsh(term)
            for w in (set(), {nu}, {1, 3, 5}, {0, 1, 2, 3}, set(range(16))):
                residual = walsh([0 if a >> 4 in w else t for a, t in enumerate(spectrum)])
                tail_res = walsh([0 if a in w else t for a, t in enumerate(walsh(tail))])
                assert residual == [16 * core[x & 15] * tail_res[x >> 4] for x in range(size)]
                assert all(not c for a, c in enumerate(walsh(residual)) if a >> 4 in w)
                checked += 1
                vanished += not any(residual)
    assert 0 < vanished < checked
    return checked, vanished


def test_bases():
    # Deterministic examples for both parts of (13).
    from random import Random
    rng = Random(501209)
    n = 12

    def centres(basis):
        result = []
        for pattern in range(1 << (n//4)):
            rows = [0]*n
            for i in range(n//2):
                if i >= n//4 and not (pattern >> (i-n//4)) & 1:
                    continue
                u, v = basis[2*i:2*i+2]
                for bit in range(n):
                    rows[bit] ^= (v if u >> bit & 1 else 0) ^ (u if v >> bit & 1 else 0)
            assert rank(rows) == n//2 + 2*pattern.bit_count()
            assert rank(rows + basis[:n//2]) == rank(rows)
            result.append(rows)
        return result

    bases = []
    for _ in range(8):
        while True:
            basis = [rng.randrange(1 << n) for _ in range(n)]
            if rank(basis) == n:
                bases.append((basis[:n//2], centres(basis)))
                break
    count = 0
    for (core, group), (other, second) in combinations(bases, 2):
        assert rank(core + other) >= 3*n//4
        for a, b in product(group, second):
            assert rank([x ^ y for x, y in zip(a, b)]) >= n//4
            assert rank(a + other) - rank(other) >= n//4
            count += 1
    return count


def test_selector_fibres():
    # Every mask and every pair of subspaces on two data bits and four
    # selector bits. Also test a single data bit with two selector pairs.
    checks = 0
    for n, t in ((2, 1), (1, 2)):
        width = 2*t*n
        size = 1 << width
        blocks = [(1 << (2*t))-1 << (2*t*j) for j in range(n)]
        alpha = [sum((sum((a >> (2*t*j + 2*i)) & 3 == 3 for i in range(t)) % 2) << j
                     for j in range(n)) for a in range(size)]
        for k in range(n + 1):
            for v in rref_subspaces(n, k):
                pivots = [sum(1 << j for j in cols) for cols in combinations(range(n), k)]
                pivots = [bits for bits in pivots if rank([u & bits for u in v]) == k]
                for dim in range(width + 1):
                    for w in rref_subspaces(width, dim):
                        directions = span(w)
                        fibre_size = len(directions)
                        reps = []
                        unseen = set(range(size))
                        while unseen:
                            rep = min(unseen)
                            reps.append(rep)
                            unseen.difference_update(rep ^ d for d in directions)
                        for mask in product(range(size), repeat=n):
                            masked = [act(v, alpha[a] ^ act(mask, a)) for a in range(size)]
                            linear = [act(v, act(mask, a)) for a in range(size)]
                            images = 1 << rank(linear[d] for d in w)
                            collisions = largest = 0
                            for rep in reps:
                                counts = Counter(masked[rep ^ d] for d in directions)
                                collisions += sum(c*c for c in counts.values())
                                largest = max(largest, len(counts))
                                assert len({linear[rep ^ d] for d in directions}) == images
                            for bits in pivots:
                                keep = sum(blocks[j] for j in range(n) if bits >> j & 1)
                                d = rank(a & keep for a in w)
                                top, bottom = 2 << (2*t), (1 << (2*t)) + 1
                                assert collisions**(2*t) * top**d <= (
                                    (size*fibre_size)**(2*t) * bottom**d)
                                assert largest**(2*t) * bottom**d >= top**d
                                checks += 1
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("Three-block inputs with quadratic controls", test_program())
    print("Affine selector shifts", test_selectors())
    print("Isotropic restrictions (total, singular)", test_isotropy())
    print("Frequency removal inequalities", test_removing_frequencies())
    print("Dual witness (points, shared frequencies)", test_separating_function())
    print("Quotient and Walsh intersections", test_quotient())
    print("Coset correlations", test_coset_average())
    print("Maps for radical counts", test_radical_counts())
    print("Coset projections (total, zero residual)", test_whole_cosets())
    print("Pairs of centres across bases", test_bases())
    print("Selector fibres and bilinear masks", test_selector_fibres())
