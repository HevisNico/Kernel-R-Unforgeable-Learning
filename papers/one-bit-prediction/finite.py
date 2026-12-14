"""Small exact checks for the one-bit note. Python 3.10+, standard library.

All experiments are finite counting identities. They cannot establish an
asymptotic high-probability statement or a rank reduction on random hosts.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, factorial, prod


def check_three():
    counts = Counter()
    for a, b, c, d, e, u, v, w, z, p, q in product(range(2), repeat=11):
        y = (a ^ b ^ c ^ (u * v), a ^ b ^ d ^ (w * z), c ^ d ^ e ^ (p * q))
        counts[y, e == (sum(y) % 2)] += 1
    assert len(counts) == 16
    for y in product(range(2), repeat=3):
        assert (counts[y, True], counts[y, False]) == (144, 112)
    print("Three rows: 8 outcomes, each 144 correct + 112 incorrect.")
    print("Success =", Fraction(sum(n for (_, ok), n in counts.items() if ok), 2**11))


@cache
def pairings(d):
    """Match labelled slots between different rows. d is sorted by degree."""
    if not d:
        return 1
    ways = 0
    for j in range(1, len(d)):
        r = list(d)
        r[0] -= 1
        r[j] -= 1
        ways += d[j] * pairings(tuple(sorted(filter(bool, r), reverse=True)))
    return ways


@cache
def rooted(t):
    """All and connected matchings of 3t linear slots with one singleton."""
    all_count = 3 * t * pairings((3,) * (t - 1) + (2,))
    bad = sum(comb(t, j) * rooted(j)[1] * pairings((3,) * (t - j))
              for j in range(1, t, 2))
    return all_count, all_count - bad


def direct(t):
    """Second count. Fix one singleton, enumerate pairings, merge components."""
    def visit(slots, blocks):
        if not slots:
            return 1, int(len(set(blocks)) == 1)
        total = connected = 0
        i = slots[0] // 3
        for q in range(1, len(slots)):
            j = slots[q] // 3
            if i == j:
                continue
            merged = tuple(blocks[i] if x == blocks[j] else x for x in blocks)
            a, b = visit(slots[1:q] + slots[q+1:], merged)
            total += a
            connected += b
        return total, connected
    return tuple(3 * t * v for v in visit(tuple(range(1, 3*t)), tuple(range(t))))


def falling(n, k):
    return prod(range(n - k + 1, n + 1))


def count_shapes():
    print("t   all pairings   connected   kappa_t   power   success")
    for t in (3, 5, 7, 9):
        a, b = rooted(t)
        if t <= 5:
            assert direct(t) == (a, b)
        print(t, a, b, Fraction(b, factorial(t)), Fraction(3*t-1, 2*t),
              Fraction(2**t + 1, 2**(t+1)))
    assert [rooted(t)[1] // factorial(t) for t in (3, 5, 7)] == [54, 5832, 953532]
    for n in (11, 12, 19, 47, 100):
        p = Fraction(324 * falling(n, 11), falling(n, 5)**3)
        p_alt = (Fraction(3 * 3 * (n-3) * (n-4), comb(n, 3)**2)
                 * Fraction(falling(n-5, 6), falling(n-3, 2)**3))
        assert p == p_alt
    print("3-row probability: both counting formulas agree for 5 sizes.")


def check_two_pins():
    # Keep u,v known. All other coordinates are independent fair bits.
    for u, v in product(range(2), repeat=2):
        matches = 0
        for a, b, p, q, r, s in product(range(2), repeat=6):
            y1 = a ^ b ^ u ^ (p*q)
            y2 = a ^ b ^ v ^ (r*s)
            matches += int((y1 ^ y2) == (u ^ v))
        assert Fraction(matches, 64) == Fraction(5, 8)
    for n in (8, 10, 23, 100):
        p = Fraction(18 * falling(n, 8), falling(n, 5)**2)
        p_alt = (Fraction(3 * (n-3), comb(n, 3))
                 * Fraction(falling(n-4, 4), falling(n-3, 2)**2))
        assert p == p_alt
    print("Two pins: all 4 assignments give gap 1/8; pair probabilities agree.")


def fixed_host():
    # Exhaust all constant, linear and quadratic coefficients and all seeds.
    best = [0, 0]
    witness = 0
    for mask in product(range(2), repeat=7):
        successes = [0, 0]
        accepted = [0, 0]
        q_on_uniform = 0

        def test(u, v, w):
            mons = (1, u, v, w, u*v, u*w, v*w)
            return sum(c*z for c, z in zip(mask, mons)) % 2

        for a, b, c, d, e in product(range(2), repeat=5):
            y = (a ^ c ^ d ^ (b*e), a ^ b ^ c ^ (d*e), b ^ d ^ e ^ (a*c))
            q = test(*y)
            successes[a] += int(q == a)
            accepted[a] += q
        j = int(any(mask[4:]))
        best[j] = max(best[j], sum(successes))
        if mask == (1, 0, 0, 1, 1, 0, 0):
            witness = sum(successes)
        q_on_uniform = Fraction(sum(test(*z) for z in product(range(2), repeat=3)), 8)
        p0, p1 = (Fraction(x, 16) for x in accepted)
        adv = abs(Fraction(sum(successes), 32) - Fraction(1, 2))
        assert max(abs(p0-q_on_uniform), abs(p1-q_on_uniform)) == (
            abs((p0+p1)/2 - q_on_uniform) + adv)
    assert best == [20, 22] and witness == 22
    print("Fixed 5-bit example: affine optimum 20/32, quadratic optimum 22/32.")
    print("Pin identity checked for all 128 tests on that example.")


def finite_walsh_check():
    # Exhaust every symmetric zero-diagonal matrix up to size 5.
    count = 0
    for m in range(1, 6):
        pairs = list(combinations(range(m), 2))
        words = list(product(range(2), repeat=m))
        for coefs in product(range(2), repeat=len(pairs)):
            edges = [e for e, v in zip(pairs, coefs) if v]
            a = [sum(1 << (i+j-k) for i, j in edges if k in (i, j)) for k in range(m)]
            pivots = {}
            for row in a:
                while row and row.bit_length() in pivots:
                    row ^= pivots[row.bit_length()]
                if row:
                    pivots[row.bit_length()] = row
            r = len(pivots)
            vals = [(-1)**sum(x[i]*x[j] for i, j in edges) for x in words]
            for k in range(m):
                for i in range(len(vals)):
                    j = i ^ (1 << k)
                    if i < j:
                        vals[i], vals[j] = vals[i]+vals[j], vals[i]-vals[j]
            assert r % 2 == 0
            assert sum(v != 0 for v in vals) == 2**r
            assert {abs(v) for v in vals if v} == {2**(m-r//2)}
            count += 1
    print("Walsh rank and magnitude:", count, "alternating matrices checked.")


if __name__ == "__main__":
    check_three()
    count_shapes()
    check_two_pins()
    fixed_host()
    finite_walsh_check()
    print("PASS")
