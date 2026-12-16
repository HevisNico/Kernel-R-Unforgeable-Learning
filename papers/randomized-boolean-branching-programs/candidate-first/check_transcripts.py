"""Exact finite checks for transcripts.tex, using Python 3.10+.

The lists below are arbitrary toy lists. These checks cover combinatorial
steps and do not instantiate the asymptotic extractor.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb


def words(b):
    return product((0, 1), repeat=b)


def histories(n, u, ranks):
    """Run all ideal words. Recover the ordered answers by replay."""
    d = len(u)
    for y in words(u[-1]):
        for a in words(d):
            unused = list(range(n))
            path = []
            for i, size in enumerate(u):
                path.append(unused.pop(ranks[i, y[:size], a[:i]]))
            assigned = dict(zip(path, a))
            unused = list(range(n))
            b = ()
            for i, size in enumerate(u):
                j = unused.pop(ranks[i, y[:size], b])
                b += (assigned[j],)
            assert b == a
            yield y, a, tuple(path), tuple(sorted(assigned.items()))


def collision(n, u):
    """Probability of equal final sets under the random policy."""
    d = len(u)
    p = [Fraction(1)]
    p.extend(Fraction(1, 2**(b+i)) for i, b in enumerate(u))
    p.append(Fraction(0))
    return sum((p[i]-p[i+1])/comb(n-i, n-d) for i in range(d+1))


def all_small_schedules():
    counts = paths = 0
    for n, u in [(4, (0, 1)), (4, (1, 1)), (5, (0, 1)), (5, (1, 1)),
                 (6, (0, 0, 0))]:
        d = len(u)
        keys = [(i, y, a) for i, b in enumerate(u)
                for y in words(b) for a in words(i)]
        trials = pairs = 0
        T = 2**(d+u[-1])
        C = comb(n, d)
        for table in product(*(range(n-i) for i, y, a in keys)):
            trials += 1
            buckets = defaultdict(set)
            for y, a, path, assigned in histories(n, u, dict(zip(keys, table))):
                R = tuple(sorted(path))
                assert (y, assigned) not in buckets[R]
                buckets[R].add((y, assigned))
                paths += 1
            N = [len(buckets[R]) for R in combinations(range(n), d)]
            assert sum(N) == T
            pairs += sum(t*t for t in N)
            # Exact TV identity and list truncation, using integer counts.
            tv = sum(abs(C*t-T) for t in N)
            q = (T+C-1)//C
            assert tv == 2*sum(max(C*t-T, 0) for t in N)
            assert 2*C*sum(max(t-q, 0) for t in N) <= tv
        counts += trials
        assert Fraction(pairs, trials*T*T) == collision(n, u)
    print(f"Collision formula: {counts} schedules, {paths} replayed paths")


def lift_and_cut():
    n, d, h, m = 8, 4, 2, 3
    k = n-d
    # All extensions of a single listed pair for every prefix set.
    Jsets = list(combinations(range(n), d-h))
    cases = 0
    for seed in range(32):
        def entry(J):
            z = (sum((j+3)**2 for j in J) + 7*seed) % 2**(d-h+m)
            v = tuple((z >> i) & 1 for i in range(d-h+m))
            return v[:m], tuple(zip(J, v[m:]))

        prefix = {J: entry(J) for J in Jsets}
        final = defaultdict(set)
        for R in combinations(range(n), d):
            for J in combinations(R, d-h):
                y, partial = prefix[J]
                for ext in words(h):
                    rest = zip(sorted(set(R)-set(J)), ext)
                    final[R].add((y, tuple(sorted(partial+tuple(rest)))))
            assert len(final[R]) <= comb(d, h)*2**h
        q = max(map(len, final.values()))
        u = (1, 2, 3, 3)
        table = {(i, y, a): (seed*7+sum((j+1)*v for j, v in enumerate(y+a)))
                 % (n-i) for i, b in enumerate(u)
                 for y in words(b) for a in words(i)}
        hits = []
        for y, a, path, assigned in histories(n, u, table):
            J = tuple(sorted(path[:d-h]))
            R = tuple(sorted(path))
            match = (y, tuple(sorted(zip(path[:d-h], a[:d-h])))) == prefix[J]
            hit = (y, assigned) in final[R]
            assert not match or hit
            if hit:
                hits.append((y, a, path, R))
        for j in range(d+1):
            # For each prediction budget, maximize the number of hits
            # over all collections using the indicated conditioning.
            last = defaultdict(Counter)
            current = defaultdict(Counter)
            for y, a, path, R in hits:
                last[y, a[:j]][R] += 1
                current[a[:j]][tuple(sorted(path[:j]))] += 1
            for groups, mult in ((last, 1), (current, comb(n-j, k))):
                for counter in groups.values():
                    for budget in (1, 2, 4):
                        best = sum(v for _, v in counter.most_common(budget))
                        assert best <= budget*mult*q
                        cases += 1
    print(f"Lift: {32*comb(n,d)} sets, {cases} conditional list bounds")


def affine():
    tests = 0
    for h in range(2, 9):
        for x, y in combinations(words(3), 2):
            c = Counter()
            for a in product(range(h), repeat=4):
                def f(v):
                    return (a[-1]+sum(b*t for b, t in zip(a, v))) % h
                c[f(x), f(y)] += 1
            assert len(c) == h*h and set(c.values()) == {h*h}
            tests += 1
    print(f"Affine rank choices: {tests} pairs over moduli 2 through 8")


def budgets():
    checks = 0
    for d in [2, 3, 4, 5, 8, 12, 16, 24, 32, 64, 128, 256, 512, 1024]:
        n = 2*d
        pad = ((n+1)**2-1).bit_length()
        m = d-(d.bit_length()-1).bit_length()
        T = 2**(m+d)
        u = []
        cap = Fraction(0)
        for i in range(1, d+1):
            choices = comb(n-i, d)
            ceil_F = n-i-(choices.bit_length()-1)
            assert 1 << (n-i) <= choices << ceil_F < 1 << (n-i+1)
            b = min(m, ceil_F+pad)
            if u:
                assert b >= u[-1]
            u.append(b)
            term = Fraction(T, (1 << (i-1+b))*choices)
            if b < m:
                assert term <= Fraction(2, (n+1)**2 * 2**(d-m))
            else:
                cap += Fraction(2**(1+d-i), choices)
            checks += 1
        assert u[-1] == m
        mean = Fraction(T, comb(n, d))
        excess = T*collision(n, u)-mean
        assert 0 <= excess <= cap+Fraction(2*d, (n+1)**2)
        assert cap <= 2+Fraction(32, d)
    # At the midpoint cut j=n/4 the 0.06 n budget has linear slack.
    for n in (1000, 2000, 4000, 8000):
        assert comb(3*n//4, n//2) < 1 << (3*n//4-61*n//1000)
    print(f"Thresholds: {checks} cuts, four quarter-length budgets")


if __name__ == "__main__":
    all_small_schedules()
    lift_and_cut()
    affine()
    budgets()
