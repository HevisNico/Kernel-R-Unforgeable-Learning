"""Finite checks for shrinking.tex with Python 3.10+ and assertions enabled.

Small algebraic models and parameter checks. The code does not test the
asymptotic dimension expanders, affine extractor, or spectral-gap estimates.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb

from check_rank import rank
from check_slots import field


def ceil_log(x):
    assert x >= 1
    return (x-1).bit_length()


def vandermonde():
    count = 0
    for degree, modulus in ((3, 0xB), (4, 0x13), (5, 0x25)):
        q = 2**degree
        mul = field(q, modulus)
        for t in (2, 3, 4):
            columns = []
            for x in range(q):
                col, y = 0, 1
                for j in range(t):
                    col |= y << (degree*j)
                    y = mul[y][x]
                columns.append(col)
            for picked in combinations(columns, t):
                assert rank(picked) == t
                count += 1
    print(f"Vandermonde checks: {count} binary column sets")


def arrangements():
    # A toy list of 4-by-2 matrices. Use the actual average multiplier
    # rather than the loose union bound on failure of full column rank.
    w, b = 4, 2
    tests = [S for j in (3, 4) for S in combinations(range(w), j)]
    matrices = list(product(range(1 << b), repeat=w))
    flags = [tuple(int(rank(M[i] for i in S) < b) for S in tests)
             for M in matrices]
    rates = [Fraction(sum(f[i] for f in flags), len(flags))
             for i in range(len(tests))]
    assert all(r <= Fraction(2**b-1, 2**len(S)) for r, S in zip(rates, tests))
    failures = [0]*len(tests)
    for step in range(64):
        old = sum(1 << f for f in failures)
        totals = [sum(1 << (x+y) for x, y in zip(failures, row)) for row in flags]
        mean = Fraction(sum(totals), len(totals))
        expected = sum((1 << f)*(1+r) for f, r in zip(failures, rates))
        assert mean == expected and min(totals) <= mean <= old*(1+max(rates))
        i = totals.index(min(totals))
        failures = [x+y for x, y in zip(failures, flags[i])]
        assert sum(1 << f for f in failures) == totals[i]
    print(f"Greedy list: {len(flags)*len(tests)} rank tests, {step+1} potential steps")


def limited_independence():
    # Four-wise independent row labels. Compare the fourth moment of
    # a sum of unrelated membership tests against the independent law.
    F = field(8, 0xB)
    table = Counter()
    seen = Counter()
    masks = (0x03, 0x57, 0xE2, 0xB9, 0xBF, 0x29, 0xA8, 0x70)
    for a, b, c, d in product(range(8), repeat=4):
        word = [a ^ F[x][b ^ F[x][c ^ F[x][d]]] for x in range(8)]
        seen[tuple(word[i] for i in (0, 1, 4, 7))] += 1
        table[sum((m >> x) & 1 for m, x in zip(masks, word))] += 1
    assert len(seen) == 8**4 and max(seen.values()) == 1
    law = Counter({0: 1})
    for mask in masks:
        follow = Counter()
        for i, size in law.items():
            follow[i] += size*(8-mask.bit_count())
            follow[i+1] += size*mask.bit_count()
        law = follow
    shift = sum(m.bit_count() for m in masks)
    for t in range(1, 5):
        def moment(weights):
            return Fraction(sum(v*(8*i-shift)**t for i, v in weights.items()),
                            sum(weights.values()))
        assert moment(table) == moment(law)
    print(f"Row labels: {sum(table.values())} cubics, four matching moments")


def projections():
    # Aggregate deficits are the maximum over subsets at every stage.
    # Check the transition under disjoint new projection blocks.
    count = 0
    for before in product(range(6), repeat=3):
        for after in product(*(range(v+1) for v in before)):
            old = sum(max(0, 4-v) for v in before)
            extra = max(sum(before[j]-2*after[j] for j in range(3) if j in S)
                        for i in range(4) for S in combinations(range(3), i))
            assert 2*sum(max(0, 2-x) for x in after) <= old+extra
            count += 1
    # Illustrate how the word lengths are budgeted. D here is a bit
    # length, not an instruction to allocate a 2**D-element table.
    chains = steps = 0
    for u in range(1, 33):
        D = 2**(512*u)
        U = D**2
        a = D//32
        tau_log = ceil_log(128*200*u)
        for initial in (a+1, 2*a, D+1, D*2**(128*u), D*2**(128*u)-1):
            b, need, rounds = initial, 0, 0
            while b > a:
                new = max(a, (b+1)//2)
                width = b-new
                t = (2048*U+new-1)//new
                r = 1 << ceil_log(100*U+4*t*(width+tau_log+1))
                assert 1 <= width <= new
                assert r <= 2**16*U and new*t >= 2048*U
                need += 2*r
                b = new
                rounds += 1
            assert rounds <= 200*u and b == a
            assert need+128*128*U <= (2**26)*u*U
            steps += rounds
            chains += 1
    print(f"Projections: {count} deficit transitions, {chains} chains, {steps} steps")


def merger():
    # Check the log field-size sum when the first row count grows
    # exponentially in u and all subsequent row counts are fixed.
    paths = stages = 0
    for u in range(1, 257):
        s = 8+ceil_log(u)
        spent = 0
        total = Fraction(0)
        eta = Fraction(1, 256)
        for i in range(s+1):
            allowance = eta/4 if i == 0 else eta/(4*2**(s-i))
            rows = 2**(13*u if i == 0 else 13)
            unit = 8*rows/allowance
            assert unit.denominator == 1
            degree = 8*2**(1+i)*ceil_log(unit.numerator)
            spent += degree
            total += allowance
            stages += 1
        assert total < eta
        assert spent <= 16*(13*u+13)+16*2**s*(2*(13+13)+2)
        assert spent <= 2**20*u
        paths += 1
    print(f"Merger accounting: {paths} parameters, {stages} stages")


def advice():
    # Check rounding and the entropy margin on finite models of the
    # final inequality independent of the asymptotic upper limit on v.
    cases = free = 0
    for n in (256, 511, 512, 1024, 2047, 4096):
        choose = 1
        for k in range(n+1):
            bits = ceil_log(choose)
            for v in range(1, n.bit_length()-1):
                scale = 2**v
                h = (n+scale-1)//scale
                s = max(0, bits-n+h)
                assert 0 <= s <= h
                assert (bits-n-s)*scale <= -n
                if (2*k-n)**2*scale >= 4*n*n:
                    assert s == 0
                    free += 1
                cases += 1
            choose = choose*(n-k)//(k+1)
    print(f"Advice rounding: {cases} budgets, {free} zero-advice implications")


def matchings(pool):
    if not pool:
        yield ()
        return
    for i in range(1, len(pool)):
        for more in matchings(pool[1:i]+pool[i+1:]):
            yield ((pool[0], pool[i]),)+more


def pair_test():
    from functools import lru_cache

    # Small truth tables with one unreserved candidate. Use full parity
    # as a toy starting function and one read below the cut. For each
    # prefix test the actual one-sided deficit, maximizing over both labels.
    count = edges = tables = 0
    for n in (8, 10, 12):
        d = n//2
        j = d-1
        t = j-1
        pool = tuple(range(1, 2*t+1))
        freq = Counter()
        for matching in matchings(pool):
            for choices in product(*matching):
                freq[tuple(sorted(choices))] += 1
        assert len(freq) == comb(2*t, t) and len(set(freq.values())) == 1
        tables += sum(freq.values())//2**t

        pairs = tuple(zip(pool[::2], pool[1::2]))
        truth = {x: (x.bit_count() & 1)*int(any(
            (x >> i) & (x >> k) & 1 for i, k in pairs)) for x in range(1 << n)}

        @lru_cache(None)
        def ones(S, a):
            if S == (1 << n)-1:
                return truth[a]
            i = (~S) & (S+1)
            return ones(S | i, a)+ones(S | i, a | i)

        @lru_cache(None)
        def hit(S, a, y):
            if S.bit_count() < j:
                return max(hit(S | bit, a, y)+hit(S | bit, a | bit, y)
                           for bit in (1 << i for i in range(n)) if not S & bit)
            # Each of the two leaves has a target count L. Choose
            # whichever subset of the leaves gives the largest deficit.
            L = 1 << (n-d-1)
            worst = 0
            for i in range(n):
                b = 1 << i
                if S & b:
                    continue
                row = [ones(S | b, a | c) for c in (0, b)]
                if y == 0:
                    row = [2*L-x for x in row]
                worst = max(worst, sum(max(0, L-x) for x in row))
            return int(4*worst > 2*L)  # alpha = 1/4

        assert hit(0, 0, 0) == 0
        assert 2 <= hit(0, 0, 1) <= 2**j
        count += sum(1 for S in range(1 << n) if S.bit_count() == j)*2**(j+1)
        empty = []
        for pick in product(*pairs):
            S = 1 + sum(1 << x for x in pick)
            for bit in (0, 1):
                assert ones(S, bit) == 0 and hit(S, bit, 1) == 1
                empty.append((S, bit))
        for r in range(1, j+1):
            for S, a in empty:
                deg = 0
                for U, b in empty:
                    c = ((a ^ b) & S & U).bit_count()
                    if 1 <= c <= r - (S & ~U).bit_count():
                        deg += 1
                assert deg == sum(comb(t, i) for i in range(r)) >= 2**(r-1)
                edges += deg
        ones.cache_clear()
        hit.cache_clear()
    print(f"Prefix deficits: {count} tests, {tables} matchings, "
          f"{edges} ordered edges across scales")


if __name__ == "__main__":
    vandermonde()
    arrangements()
    limited_independence()
    projections()
    merger()
    advice()
    pair_test()
