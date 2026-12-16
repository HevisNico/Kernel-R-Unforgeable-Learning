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


def edges_and_paths():
    # Feasibility in (5), directly from every three-query tree.
    n, d = 5, 3
    u = (0, 0, 0)
    keys = [(i, (), a) for i in range(d) for a in words(i)]
    vertices = [(R, a) for R in combinations(range(n), d) for a in words(d)]
    realized = [set() for _ in range(d)]
    trees = 0
    for table in product(*(range(n-i) for i, y, a in keys)):
        rows = []
        for y, a, path, assigned in histories(n, u, dict(zip(keys, table))):
            rows.append((a, (tuple(sorted(path)), tuple(v for j, v in assigned))))
        for (a, v), (b, w) in combinations(rows, 2):
            for r in range(1, d+1):
                if a[:d-r] == b[:d-r]:
                    realized[r-1].add((v, w))
                    realized[r-1].add((w, v))
        trees += 1
    for r in range(1, d+1):
        assert realized[r-1] == edge_set(vertices, r)
    print(f"Two-path feasibility: {trees} trees, "
          f"{d*len(vertices)**2} ordered tests")


def edge_set(vertices, r):
    ans = {v: dict(zip(*v)) for v in vertices}
    pairs = set()
    for v, w in combinations(vertices, 2):
        a, b = ans[v], ans[w]
        u = len(a.keys()-b.keys())
        c = sum(a[i] != b[i] for i in a.keys() & b.keys())
        if 1 <= c <= r-u:
            pairs.update(((v, w), (w, v)))
    return pairs


def max_hits(n, d, vertices):
    """Unrestricted recursion for one fixed candidate, counting hits."""
    from functools import lru_cache

    @lru_cache(None)
    def visit(prefix):
        if not prefix:
            return 0
        # The next query must lie in at least one surviving set.
        remaining = set(i for v in prefix for i, b in v)
        if not remaining:
            return 1
        best = 0
        for i in remaining:
            children = [[] for _ in range(2)]
            for v in prefix:
                a = dict(v)
                if i in a:
                    bit = a.pop(i)
                    children[bit].append(tuple(a.items()))
            best = max(best, sum(visit(tuple(sorted(g))) for g in children))
        return best

    assert all(len(R) == len(a) == d and max(R) < n for R, a in vertices)
    return visit(tuple(sorted(tuple(zip(*v)) for v in vertices)))


def flips():
    from check_choices import gf8_mul as mul

    n, d = 5, 3
    sets = list(combinations(range(n), d))
    entries = [(R, (i % 2, (i//2) % 2, 0)) for i, R in enumerate(sets)]
    base = max_hits(n, d, entries)
    base_edges = [edge_set(entries, r) for r in range(1, d+1)]
    for w in words(n):
        rename = {(R, a): (R, tuple(b ^ w[i] for i, b in zip(R, a)))
                  for R, a in entries}
        moved = list(rename.values())
        assert max_hits(n, d, moved) == base
        for r, edges in enumerate(base_edges, 1):
            assert {(rename[v], rename[x]) for v, x in edges} == edge_set(moved, r)

    def evaluate(R, z):
        x = 0
        for i in reversed(range(n)):
            x = mul(x, z) ^ (i in R)
        return x

    tests = pairs = 0
    for z in range(8):
        value = {R: evaluate(R, z) for R in sets}
        hist = defaultdict(Counter)
        for s, t in product(range(8), repeat=2):
            masks = {R: mul(s, value[R]) ^ t for R in sets}
            for R, S in combinations(sets, 2):
                hist[R, S][masks[R], masks[S]] += 1
            L = [(R, tuple(b ^ ((masks[R] >> i) & 1) for i, b in enumerate(a)))
                 for R, a in entries]
            h = max_hits(n, d, L)
            for r in range(1, d+1):
                e = len(edge_set(L, r))
                assert h*h*2**r <= 2**d*(h+e)
                tests += 1
        for (R, S), counter in hist.items():
            if value[R] != value[S]:
                assert len(counter) == 64 and set(counter.values()) == {1}
                pairs += 1
    print(f"Translations: {2**n} global flips, {pairs} uniform mask pairs, "
          f"{tests} bounds against exact maxima")

    # Read one index per pair, choosing the side by the previous answer.
    # Mask all but the last answer to zero, using the final set alone.
    for d in range(2, 9):
        L = []
        for a in words(d):
            R = (0,) + tuple(2*i+a[i-1] for i in range(1, d))
            L.append((R, a))
        shifted = [(R, (0,)*(d-1)+(a[-1],)) for R, a in L]
        assert Counter(R for R, a in L) == Counter(R for R, a in shifted)
        assert max_hits(2*d, d, L) == 2**d
        assert max_hits(2*d, d, shifted) == 2
    print("Pair schedules at depths 2 through 8: full hit count falls to 2")


if __name__ == "__main__":
    all_small_schedules()
    lift_and_cut()
    affine()
    budgets()
    edges_and_paths()
    flips()
