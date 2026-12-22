"""Finite checks for A canonical core for local expansion, Kernel R.
Python 3.10+ and SciPy (only to find candidates for exact LP certificates).
No part of this script verifies a theorem about infinite graphs or limits.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations
from scipy.optimize import linprog


def graphs():
    """One labelled representative per isomorphism type, no external graph data."""
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        seen = set()
        for code in range(1 << len(pairs)):
            if code in seen:
                continue
            edges = [e for i, e in enumerate(pairs) if code >> i & 1]
            for p in permutations(range(n)):
                seen.add(sum(1 << pairs.index(tuple(sorted((p[i], p[j]))))
                             for i, j in edges))
            yield n, edges
        assert len(seen) == 1 << len(pairs)


def lp(rows, rhs, n):
    """Primal and dual witnesses. The cap rows are included explicitly."""
    sol = linprog([-1]*n, A_ub=rows, b_ub=[float(z) for z in rhs],
                  bounds=(0, None), method='highs')
    assert sol.success
    def rat(z):
        return Q(float(z)).limit_denominator(100000)
    x = tuple(map(rat, sol.x))
    y = tuple(rat(-z) for z in sol.ineqlin.marginals)
    assert min(x) >= 0 and min(y) >= 0
    assert all(sum(a*b for a, b in zip(row, x)) <= cap
               for row, cap in zip(rows, rhs))
    assert all(sum(w*row[i] for w, row in zip(y, rows)) >= 1 for i in range(n))
    assert sum(x) == sum(w*cap for w, cap in zip(y, rhs))
    return x


def test(n, edges, K, a, b, c, T):
    full = (1 << n) - 1
    V = range(n)
    subsets = range(1, full+1)
    bits = tuple(tuple(i for i in V if S >> i & 1) for S in range(full+1))
    adj = [0]*n
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    D = max(1, max(map(int.bit_count, adj)))
    def cut(F, R):
        return sum((adj[i] & (R ^ F)).bit_count() for i in bits[F])
    @lru_cache(None)
    def components(S):
        out = []
        while S:
            f = S & -S
            while True:
                z = f
                for i in bits[f]:
                    z |= S & adj[i]
                if z == f:
                    break
                f = z
            out.append(f)
            S ^= f
        return tuple(out)
    small = [F for F in subsets if F.bit_count() <= K]
    connected = [F for F in small if len(components(F)) == 1]
    @lru_cache(None)
    def failures(R, t):
        return tuple(F for F in connected
                     if R & F == F and cut(F, R) < t*F.bit_count())
    @lru_cache(None)
    def peels(R):
        moves = failures(R, a)
        if not moves:
            return frozenset([R])
        return frozenset(S for F in moves for S in peels(R ^ F))
    ends = peels(full)
    witnesses = [W for W in range(full+1) if all(
        cut(F, W) >= a*F.bit_count() for F in small if F & W == F)]
    assert ends.issubset(witnesses)
    mac = max(map(int.bit_count, witnesses))
    s = Q(mac, n)
    rows = [[(F >> i) & 1 for i in V] for F in small]
    rhs = [Q(cut(F, full))/a for F in small]
    rows.extend([[int(i == j) for j in V] for i in V])
    x = lp(rows, rhs+[Q(1)]*n, n)
    p = sum(x)/n

    def scores(t):
        # Exact DP. Each round is a uniform subset of the entire vertex set.
        # Coins on vertices removed earlier have no effect.
        dist = Counter({full: 1})
        lives, bad = [0]*n, [0]*n
        denom = 1 << (n*T)
        @lru_cache(None)
        def step(R):
            nexts = Counter()
            flags = 0
            for F in failures(R, t):
                flags |= F
            for mask in range(full+1):
                after = R
                for F in components(R & mask):
                    if F.bit_count() <= K and cut(F, R) < t*F.bit_count():
                        after ^= F
                nexts[after] += 1
            return nexts, flags
        for r in range(T):
            tmp = Counter()
            for R, w in dist.items():
                nexts, flags = step(R)
                for i in bits[R]:
                    lives[i] += w << (n*(T-r))
                for i in bits[flags]:
                    bad[i] += w << (n*(T-r))
                for S, z in nexts.items():
                    tmp[S] += w*z
            dist = tmp
            assert sum(dist.values()) == 1 << (n*(r+1))
        assert max(bad) <= denom*(1 << ((D+1)*K))
        return [Q(z, T*denom) for z in lives], Q(sum(bad), n*T*denom)
    uc, _ = scores(c)
    ub, eb = scores(b)
    U, B = sum(uc)/n, sum(ub)/n
    delta = Q(1 << ((D+1)*K), T)
    assert eb <= delta and b > 2*a
    L = max(Q(0), (B-eb-2*a/b)/(1-2*a/b))
    assert B-2*a/b-delta <= L <= Q(min(map(int.bit_count, ends)), n)
    assert s <= p <= U+2*c*(1-U)/a <= U+2*c/a
    def compare(y, eps):
        miss = sum(z*(1-u) for z, u in zip(y, uc))/n
        err = sum(abs(z-u) for z, u in zip(y, uc))/n
        assert miss <= 2*c*(1-U)/a
        assert err <= U-L+4*c*(1-U)/a+eps
        assert err <= U-B+4*c/a+2*a/b+delta+eps
    compare(x, 0)
    for W in witnesses:
        compare(tuple(Q((W >> i) & 1) for i in V),
                0 if W in ends else s-Q(W.bit_count(), n))
    return ends, s, p, U-L+4*c*(1-U)/a


if __name__ == '__main__':
    cases = [(Q(1, 3), Q(1), Q(1, 30)), (Q(1), Q(5, 2), Q(1, 8)),
             (Q(4, 3), Q(3), Q(1, 4)), (Q(3, 2), Q(7, 2), Q(1, 5))]
    counts = Counter()
    for n, edges in graphs():
        counts['graphs'] += 1
        for K in (1, 2, 3):
            for a, b, c in cases:
                ends, s, p, bound = test(n, edges, K, a, b, c, 6)
                counts['parameter tests'] += 1
                counts['different terminal sets'] += (len(ends) > 1)
                counts['positive LP gap'] += (p > s)
                counts['refined bound below 1 with 0 < s < 1'] += (bound < 1 and 0 < s < 1)
    assert counts['graphs'] == 52 and counts['parameter tests'] == 624
    for key, value in counts.items():
        print(key, value)
    five = [(0,1), (0,2), (0,3), (1,2), (1,3), (2,4)]
    ends, s, p, _ = test(5, five, 2, *cases[2], 6)
    assert ends == {0, 15} and s == Q(4,5)
    print("five-vertex example, survivor sizes", sorted(map(int.bit_count, ends)))
    ends, s, p, _ = test(3, [(0,1), (1,2), (0,2)], 2, *cases[3], 6)
    assert s == 0 and p == Q(2,3)
    print("triangle, s and p", s, p)
    print("All finite checks passed.")
