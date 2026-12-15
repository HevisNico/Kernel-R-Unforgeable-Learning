"""Finite checks for Shorter seeds for candidate-first exposure (Python 3.10+).

These test linear algebra, accounting, and a small adaptive observer. They
do not instantiate the asymptotic constructions or prove the theorems.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random

rng = Random(94)


def dot(a, b):
    return (a & b).bit_count() & 1


def ev(rows, x):
    return sum(dot(r, x) << j for j, r in enumerate(rows))


def basis(vs):
    pivots = {}
    for x in vs:
        while x:
            i = x.bit_length() - 1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return tuple(pivots.values())


def rank(vs):
    return len(basis(vs))


def ker(rows, w):
    return basis(x for x in range(1 << w) if ev(rows, x) == 0)


def on(rows, space):
    return rank(ev(rows, x) for x in space)


def span(vs):
    a = [0]
    for v in vs:
        a += [x ^ v for x in a]
    return tuple(sorted(a))


def spaces(w, r):
    # All r-spaces once, for small w only.
    return sorted({span(s) for s in combinations(range(1, 1 << w), r) if rank(s) == r})


def test_duality():
    # Exhaust every U of dimension 3 in 5 bits and each 3 by 5 matrix.
    # Check the dual intersection implication without assuming full ambient rank.
    checks = count = 0

    # Encode a set of nonzero vectors by the bit positions they index.
    def mask(vs):
        return sum(1 << x for x in vs if x)

    kernels = [mask(span(ker(M, 5))) for M in product(range(32), repeat=3)]
    distinct = set(kernels)
    for U in spaces(5, 3):
        rows = basis(U)
        perp = ker(rows, 5)
        orth = mask(span(perp))
        target = {v: ev(rows, v) for v in range(32)}
        # The kernel alone determines both sides of the implication.
        for K in distinct:
            if not (K & orth):
                images = [target[v] for v in range(32) if (K >> v) & 1]
                assert len(images) >= 3 and 0 not in images and len(set(images)) == len(images)
        checks += len(kernels)
        count += sum(not (K & orth) for K in kernels)
    assert checks == 5_079_040 and count == 3_333_120
    print(f"Duality: {checks} pairs, {count} satisfying the hypothesis")


def test_parent():
    # Children have independent raw inputs. The parent syndrome sums the
    # child syndromes. Test both parts of invariant (7) by direct enumeration.
    count = 0
    coupled = 0
    for _ in range(250):
        w = 5
        raw = tuple(1 << i for i in range(w))
        H = [[rng.randrange(32) for _ in range(2)] for i in range(2)]
        P = [[rng.randrange(1, 32)] for i in range(2)]
        if any(on(P[i], ker(H[i], w)) != 1 for i in range(2)):
            continue
        Q = []
        for i in range(2):
            while True:
                temp = [rng.randrange(32) for _ in range(5)]
                if on(temp, ker(P[i], w)) == 4:
                    Q.append(temp)
                    break
        assert all(on(P[i], raw) == 1 for i in range(2))
        Hsum = [x | y << w for x, y in zip(*H)]
        old = [P[0][0], P[1][0] << w]
        proxy = Q[0] + [x << w for x in Q[1]]
        V0 = ker(Hsum + old, 2*w)
        assert on(proxy, ker(old, 2*w)) == 8
        R0 = basis(ev(proxy, v) for v in V0)
        new = [rng.randrange(1 << 10) for _ in range(3)]
        if on(new, R0) != 3:
            continue

        def compose(rows):
            return [sum(dot(a, ev(proxy, 1 << j)) << j for j in range(10))
                    for a in rows]

        PP = old + compose(new)
        assert on(PP, ker(Hsum, 2*w)) == len(PP)
        separate = ker(H[0] + [x << w for x in H[1]], 2*w)
        if on(PP, separate) < len(PP):
            coupled += 1
        U = ker(PP, 2*w)
        temp = [rng.randrange(1 << 10) for _ in range(7)]
        if on(temp, basis(ev(proxy, v) for v in U)) == len(U):
            assert on(compose(temp), U) == len(U)
        count += 1
    assert count > 100 and coupled > 0
    print(f"Parent: {count} successful projections, {coupled} need the summed constraint")


def test_merge():
    # Actual spans and the recurrence d_i(S), using random sparse neighborhoods.
    # Use small parameters to get both good and bad trials.
    valid = full = failures = 0
    for _ in range(2500):
        B = 4
        m = 8
        masks = []
        for i in range(B):
            msk = sum(3 << (2*j) for j in rng.sample(range(B), rng.randrange(1, B+1)))
            masks.append(msk)
        c = [rng.randrange(1, 4) for _ in range(B)]
        spaces_S = [tuple(1 << t for t in range(m)
                           if any((S >> i) & 1 and (masks[i] >> t) & 1 for i in range(B)))
                    for S in range(1 << B)]
        bound = min(len(spaces_S[S]) + sum(c[i] for i in range(B) if not (S >> i) & 1)
                    for S in range(1 << B))
        P = ()
        ok = True
        for i in range(B):
            next_P = basis(P + tuple(rng.getrandbits(m) & masks[i] for _ in range(c[i]+2)))
            for S in range(0, 1 << B, 1 << (i+1)):
                old = rank(P + spaces_S[S])
                inc = rank(next_P + spaces_S[S]) - old
                capacity = rank(P + spaces_S[S | (1 << i)]) - old
                if inc < min(c[i], capacity):
                    ok = False
            P = next_P
        if ok:
            valid += 1
            assert len(P) >= bound
            if bound == m:
                assert len(P) == m
                full += 1
        else:
            failures += 1
    assert full > 10 and failures > 0
    print(f"Merge: {valid} trials meet local inequalities, {full} have full capacity")


def test_candidate_first():
    # Conditional equations for a header-indexed linear map on every face.
    # Verify a case with exceptional headers and a nonuniform real candidate.
    n, k, m = 7, 5, 2
    table = []
    for x in range(1 << n):
        h = dot(x, 0b1111111)
        # One good header, one bad. For h=0 use a row of weight 3, for h=1 zero.
        table.append(h + 2 * (0 if h else dot(x, 0b0000111)))
    good = set(range(1 << m))
    for free in combinations(range(n), k):
        mask = sum(1 << i for i in free)
        for y in range(1 << m):
            for anchor in range(1 << n):
                if anchor & mask:
                    continue
                count = sum(table[anchor | shift] == y for shift in range(1 << n)
                            if shift & mask == shift)
                if count < (1 << (k-m)):
                    good.discard(y)
    assert good == {0, 1, 2}
    total = 0
    for y in range(1 << m):
        @lru_cache(None)
        def best(xs, used):
            if used.bit_count() == n-k:
                return max(0, len(xs) - (1 << m) * sum(table[x] == y for x in xs))
            return max(sum(best(tuple(x for x in xs if (x >> i) & 1 == bit),
                                used | (1 << i)) for bit in (0, 1))
                       for i in range(n) if not (used >> i) & 1)
        total += best(tuple(range(1 << n)), 0)
    advantage = Fraction(total, 1 << (n+m))
    assert advantage == Fraction(1, 4)
    print(f"Candidate-first: {len(good)} of 4 good candidates, exact gap {advantage}")


def test_adaptive_parity():
    # A toy union of affine pieces with fresh forced parities. Enumerate
    # all input strings and count the fair-coin outcomes of the observer.
    n, d = 13, 9
    pieces = [tuple(off ^ x for x in span([rng.getrandbits(n) for _ in range(3)]))
              for off in (7, 321)]
    union = set().union(*pieces)

    def visit(mask, value, steps):
        current = [tuple(x for x in P if x & mask == value) for P in pieces]
        current = [P for P in current if P]
        if not current:
            assert not any(x & mask == value for x in union)
            return 0
        if steps == 3:
            return 1 << (n-mask.bit_count())
        available = [i for i in range(n) if not (mask >> i) & 1]
        P = current[0]
        for j in range(1, 4):
            for bits in combinations(available, j):
                parity = sum(1 << i for i in bits)
                if len({dot(x, parity) for x in P}) == 1:
                    branches = span([1 << i for i in bits])
                    assert sum(dot(x, parity) != dot(P[0], parity)
                               for x in branches) * 2 == len(branches)
                    assert (mask | parity).bit_count() <= d
                    return sum(visit(mask | parity, value | x, steps+1) for x in branches)
        raise AssertionError("no short parity")

    count = visit(0, 0, 0)
    assert len(union) <= count <= (1 << n) * (comb(3, 0) + comb(3, 1)) // 8
    print(f"Parity observer: all {len(union)} covered points accepted, ideal {count}/{1<<n}")


def test_integer_budgets():
    # Huge powers are represented by their exponents. The bounds below
    # concern widths and descriptions only. They assume h + b <= Delta/4.
    j0 = 320
    for j in range(j0, 2401):
        next_j = max(j0, (4*j + 4)//5)
        assert 5*next_j >= 4*j
        assert 64 * 100 < 2**(j//5)
        if j != j0:
            assert j > next_j
            q = 2**(j-next_j)
            assert (2*q-1)**5 >= 2**5*q
    assert 4 * (4**2 + 512**2) * 100 < 2**(2*j0//5)
    assert 8 * 2**256 > (8*3)**5
    print("Width exponents: 2081 dyadic levels checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the assertions are enabled.")
    test_duality()
    test_parent()
    test_merge()
    test_candidate_first()
    test_adaptive_parity()
    test_integer_budgets()
