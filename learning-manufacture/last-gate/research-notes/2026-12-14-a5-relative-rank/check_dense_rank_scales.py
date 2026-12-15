#!/usr/bin/env python3
"""Finite checks for A5_dense_rank_scales.md, Python 3.10+.

Use ordinary Python with assertions enabled. All combinatorial and norm
identities use integers or fractions. The comparison with a real exponential
in the MOD-3 derivative check uses a floating-point tolerance.
"""
from collections import Counter
from fractions import Fraction as Fr
from itertools import combinations, product
from math import comb, prod, sqrt
from random import Random


def dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def walsh(values):
    f = list(values)
    h = 1
    while h < len(f):
        for start in range(0, len(f), 2 * h):
            for i in range(start, start + h):
                f[i], f[i + h] = f[i] + f[i + h], f[i] - f[i + h]
        h *= 2
    assert h == len(f)
    return f


def rank(rows):
    pivots = {}
    for value in rows:
        a = value
        while a:
            idx = a.bit_length() - 1
            if idx not in pivots:
                pivots[idx] = a
                break
            a ^= pivots[idx]
    return len(pivots)


def test_adaptive():
    # Normalized sign tables on three letters. Unnormalized basis vectors
    # keep the leaf coefficients rational. The norm calculation accounts
    # for the squared lengths of these vectors.
    dictionary = [(1, a, b) for a, b in product((1, -1), repeat=2)]
    vectors = [(1, 1, 1), (1, -1, 0), (1, 1, -2)]
    rng = Random(501209)
    trials = leaves = score_checks = 0

    def evaluate(row, x):
        return prod(u[a] for u, a in zip(row, x, strict=True))

    def expand(terms, basis=(), misses=0):
        if not terms:
            return
        if not terms[0][1]:
            c = sum(w for w, _ in terms)
            if c:
                yield c, basis, misses
            return
        first = Counter(tables[0] for _, tables in terms).most_common(1)[0][0]
        for j, v in enumerate(vectors):
            vec = tuple(a * b for a, b in zip(v, first, strict=True))
            transformed = []
            for w, tables in terms:
                x = w * Fr(dot(tables[0], vec), dot(vec, vec))
                if x:
                    transformed.append((x, tables[1:]))
            if j:
                assert 4 * len(transformed) <= 3 * len(terms)
            yield from expand(transformed, basis + (vec,), misses + (j != 0))

    for m in range(1, 6):
        words = list(product(range(3), repeat=m))
        for t in (1, 2, 4, 9, 15):
            terms = [(rng.choice((-7, -1, 1, 4)),
                      tuple(rng.choice(dictionary) for _ in range(m))) for _ in range(t)]
            if t >= 4:
                # A nontrivial exact cancellation, not identical terms.
                tail = terms[0][1][1:]
                terms += [(2**200 * w, (u,) + tail)
                          for u, w in zip(dictionary, (1, -1, -1, 1))]
            d = 0
            while len(terms) * 3**(d + 1) >= 4**(d + 1):
                d += 1
            result = list(expand(terms))
            spectrum = Counter(j for _, _, j in result)
            assert all(j <= d and count <= comb(m, j) * 2**j for j, count in spectrum.items())
            sq = Fr(0)
            for x in words:
                original = sum(w * evaluate(row, x) for w, row in terms)
                rebuilt = sum(w * evaluate(row, x) for w, row, _ in result)
                assert rebuilt == original
                score_checks += 1
                sq += original**2
            sq /= len(words)
            norm = sum(w * w * prod(Fr(dot(u, u), 3) for u in row)
                       for w, row, _ in result)
            assert norm == sq
            cost = sum(abs(w) * prod(1 if u[0] and abs(u[1]) == abs(u[2]) == 1
                                     else sum(map(abs, u)) for u in row)
                       for w, row, _ in result)
            envelope = sum(comb(m, j) * 2**j * 9**j for j in range(min(m, d) + 1))
            assert cost**2 <= envelope * sq
            trials += 1
            leaves += len(result)
    return trials, leaves, score_checks


def test_block_dual():
    # On a ternary alphabet different normalized signs have inner
    # product of magnitude 1/3. Test the dual coefficients exactly.
    count = 0
    for t in range(2, 82):
        k = 1
        while 3**k < t * t:
            k += 1
        for sign in (-1, 1):
            overlap = Fr(sign, 3**k)
            a = 1 / (1 - overlap**2)
            b = -overlap * a
            assert a + b * overlap == 1 and a * overlap + b == 0
            dual_sq = a*a + b*b + 2*a*b*overlap
            assert dual_sq == a
            assert dual_sq <= (1 + Fr(2, t**4))**2
            count += 1
    return count


def test_fourth_roots():
    n = 0
    for w in range(4097):
        assert (1j)**(w % 4) == (-1)**comb(w, 2) * (1j)**(w % 2)
        n += 1
    return n


def qsign(edges, x, lin=0):
    return (-1)**(sum((x & edge) == edge for edge in edges) + (x & lin).bit_count())


def polar(edges, n):
    return [sum(edge ^ (1 << i) for edge in edges if edge & (1 << i))
            for i in range(n)]


def test_walsh_and_derivative():
    n = 4
    N = 1 << n
    monomials = [sum(1 << i for i in e) for e in combinations(range(n), 2)]
    bound = ((2 + sqrt(3)) / 4)**n
    count = 0
    for mask in range(1 << len(monomials)):
        edges = [e for i, e in enumerate(monomials) if mask >> i & 1]
        d = rank(polar(edges, n))
        assert not d % 2
        for lin in range(N):
            values = [qsign(edges, x, lin) for x in range(N)]
            coeffs = walsh(values)
            nz = [a for a in coeffs if a]
            assert len(nz) == 1 << d
            assert all(w*w * (1 << d) == N*N for w in nz)
            # If theta is a cubic root, |a+b*theta+c*theta^2|^2
            # has the following exact integer formula.
            a, b, c = (sum(w for x, w in enumerate(values) if x.bit_count() % 3 == r)
                       for r in range(3))
            modulus_sq = a*a + b*b + c*c - a*b - a*c - b*c
            assert modulus_sq <= N*N * bound + 1e-10
            count += 1
    return count


def test_group_norm():
    # Two classes of two terms. Each has radius 2. Cross distances
    # are at least 12, strictly above 2*2+2*log2(2*4) = 10.
    n = 16
    pairs = [3 << (2*i) for i in range(n // 2)]
    f = [[], [pairs[0]], pairs, pairs[1:]]
    d = [[rank(polar(set(s) ^ set(t), n)) for s in f] for t in f]
    assert d[0][1] == d[2][3] == 2
    assert min(d[i][j] for i in (0, 1) for j in (2, 3)) > 10
    gram = [[Fr(1, 2**(e//2)) for e in row] for row in d]
    # Matching edges make all of the signed means positive.
    for i, j in combinations(range(4), 2):
        edges = set(f[i]) ^ set(f[j])
        assert sum(qsign(edges, x) for x in range(1 << n)) == gram[i][j] * (1 << n)
    checks = 0
    for a in product((-11, -1, 0, 1, 17), repeat=4):
        sq = sum(a[i]*a[j]*gram[i][j] for i in range(4) for j in range(4))
        class_sq = sum(a[i]*a[j]*gram[i][j] for i in range(4) for j in range(4)
                       if i//2 == j//2)
        assert class_sq <= 2 * sq
        # Expand each class in Walsh characters around its centre.
        new_cost = sum(Fr(abs(2*u + v) + 3*abs(v), 2)
                       for u, v in ((a[0], a[1]), (a[2], a[3])))
        assert new_cost**2 <= 2 * 4 * (2**2) * sq
        checks += 1
    return checks


def rref_subspaces(n, k):
    for pivots in combinations(range(n), k):
        free = [(i, j) for i, p in enumerate(pivots)
                for j in range(p+1, n) if j not in pivots]
        for mask in range(1 << len(free)):
            basis = [1 << p for p in pivots]
            for t, (i, j) in enumerate(free):
                if mask >> t & 1:
                    basis[i] |= 1 << j
            yield basis


def restrict_matrix(rows, basis):
    out = []
    for u in basis:
        image = 0
        for i, r in enumerate(rows):
            if (u >> i) & 1:
                image ^= r
        out.append(sum((((image & v).bit_count() & 1) << j) for j, v in enumerate(basis)))
    return out


def test_chain():
    n = 6
    edges = [sum(1 << i for i in e) for e in combinations(range(n), 2)]
    mask = (1 << n) - 1
    linear_forms = []
    matrices = [[0] * n]
    for j in range(n//2):
        tail = mask ^ ((1 << (2*j+2)) - 1)
        u = tail | (1 << (2*j))
        v = tail | (1 << (2*j+1))
        linear_forms.extend((u, v))
        # Polar matrix of the product of two linear forms.
        matrix = matrices[-1].copy()
        for i in range(n):
            matrix[i] ^= (v if u >> i & 1 else 0) ^ (u if v >> i & 1 else 0)
        matrices.append(matrix)
        assert rank(matrix) == 2*(j+1)
    assert rank(linear_forms) == n
    assert matrices[-1] == polar(edges, n)
    subspaces = 0
    for b in range(3):
        for basis in rref_subspaces(n, n-b):
            ranks = [rank(restrict_matrix(mat, basis)) for mat in matrices]
            assert ranks[-1] >= n - 2*b
            assert set(range(0, n-2*b+1, 2)) <= set(ranks)
            assert all(abs(a-c) <= 2 for a, c in zip(ranks, ranks[1:]))
            forms = [restrict_matrix(polar([e], n), basis) for e in edges]
            flat = [sum(r << ((n-b) * i) for i, r in enumerate(mat)) for mat in forms]
            assert rank(flat) == comb(n-b, 2)
            subspaces += 1
    assert subspaces == 1 + 63 + 651
    return subspaces



def test_edits_and_pins():
    # For 1-bit blocks, minimize cut distance after toggling any
    # subset of a common editable edge set. Test the rank loss after
    # deleting vertices for all remaining edits, with exact GF(2) ranks.
    rng = Random(501209)
    n = 8
    edges = [sum(1 << i for i in e) for e in combinations(range(n), 2)]
    mask = (1 << n) - 1
    cuts = [(u, u ^ mask) for u in range(1, (mask + 1)//2)]
    edits = 0
    pin_checks = 0
    cases = 0
    for _ in range(6):
        base = {e for e in edges if rng.randrange(2)}
        slots = rng.sample(edges, 4)
        mats = []
        for pat in range(1 << len(slots)):
            change = {e for i, e in enumerate(slots) if pat >> i & 1}
            rows = polar(base ^ change, n)
            mats.append(rows)
            edits += 1
        def cut_distance(rows, fixed):
            return max(rank([r & col & ~fixed for i, r in enumerate(rows)
                             if side >> i & 1 and not fixed >> i & 1])
                       for side, col in cuts)
        separation = min(cut_distance(rows, 0) for rows in mats)
        assert separation >= 1
        for fixed in range(1 << n):
            if fixed.bit_count() > 2:
                continue
            ds = [cut_distance(rows, fixed) for rows in mats]
            assert min(ds) >= separation - fixed.bit_count()
            pin_checks += len(mats)
        cases += 1
    return cases, edits, pin_checks


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    print("Adaptive trials, nonzero leaves, score values =", test_adaptive())
    print("Block dual estimates =", test_block_dual())
    print("Fourth-root conversions =", test_fourth_roots())
    print("Walsh and MOD-3 derivative checks =", test_walsh_and_derivative())
    print("Grouped norm examples =", test_group_norm())
    print("Subspaces for the dense chain =", test_chain())
    print("Centre differences, edits, rank-loss checks =", test_edits_and_pins())
    print("All checks passed.")
