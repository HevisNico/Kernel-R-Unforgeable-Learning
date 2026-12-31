"""Finite tests of the return-moment formula for the expanding fraction.

Exact integer arithmetic for all indicator potentials and all boundary tests.
Here D is the actual degree cap of a graph, raised to 1 for an empty edge set.
The radial recursion at the end uses the infinite cubic tree.
"""
from collections import Counter
from itertools import combinations

import numpy as np

CHECKS = Counter()
B = 64


def masks(n):
    return [np.array([i for i in range(n) if s >> i & 1], dtype=int)
            for s in range(1 << n)]


def witnesses(graph, sets, D):
    """Integer thresholds for g=h/B. Test all nonempty F contained in S."""
    n = len(graph)
    lower = np.full((len(sets), n+1), B, dtype=int)
    upper = np.full((len(sets), n+1), B*B, dtype=int)
    for s in range(1, 1 << n):
        f = s
        while f:
            k = f.bit_count()
            cut = int(graph[np.ix_(sets[f], sets[s ^ f])].sum())
            # cut/k >= 2D sqrt(h/B) iff h <= B cut^2 / (2Dk)^2.
            lower[s, k] = min(lower[s, k], (B*cut*cut)//((2*D*k)**2))
            # cut/k >= (h/B)^2 iff h^2 <= B^2 cut/k.
            upper[s, k] = min(upper[s, k], (B*B*cut)//k)
            f = (f-1) & s
    return tuple(np.minimum.accumulate(a, axis=1) for a in (lower, upper))


def test(graph, sets):
    n = len(graph)
    degree = graph.sum(axis=1)
    D = max(1, int(degree.max()))
    L = np.diag(degree) - graph
    lower, upper = witnesses(graph, sets, D)
    size = np.array([len(row) for row in sets])
    previous = {}
    for h in (1, 8, 16, 48):
        # Denominator of M_S is B*D. Python integers avoid overflow.
        M = np.broadcast_to(B*D*np.eye(n, dtype=object)-(B//2)*L,
                            (len(sets), n, n)).copy()
        for i, row in enumerate(sets):
            M[i, row, row] += h*D
        last = np.ones((2, len(sets)), dtype=bool)
        A, power = M, 1
        for T in (1, 2, 8):
            while power < T:
                A = A @ A
                power *= 2
            denom = (B*D)**(2*T)
            moments = (A*A).sum(axis=2)
            tests = np.stack((moments.max(axis=1) <= denom,
                              moments.sum(axis=1) <= n*denom))
            assert np.all(tests[0] <= tests[1]) and np.all(tests <= last)
            if T in previous:
                assert np.all(tests <= previous[T])
            previous[T], last = tests, tests
            CHECKS['sets'] += len(sets)
            cap = min(n, (D+1)**T)
            qualifying = lower[:, cap] >= h
            assert np.all(tests[0][qualifying])
            CHECKS['positive'] += int(qualifying[1:].sum())
            values = [int(size[t].max()) for t in tests]
            if values[1] > values[0]:
                CHECKS['different'] += 1
            for K in range(1, n+1):
                best = int(size[upper[:, K] >= h*h].max())
                # (v-best)/n <= (base^(1/(2T))-1)/g + g/D
                # is equivalent to comparing two integer powers.
                for v, base in zip(values, (K, K+1)):
                    b = B*B*D*n
                    lhs = b + B*D*h*(v-best) - h*h*n
                    assert lhs <= 0 or lhs**(2*T) <= base*b**(2*T)
                    one = b + B*D*h*(n-best) - h*h*n
                    CHECKS['nontrivial'] += one > 0 and one**(2*T) > base*b**(2*T)
                CHECKS['paired'] += 1


def cubic_tree():
    """Nonempty lower witnesses. The diagonal is radial at high girth."""
    print('Cubic tree, a = 1, all sites marked, g = 1/64.')
    print('  T    marked return')
    # M has diagonal 33/64 and off-diagonal 1/6. Use denominator 192.
    p = [1]
    assert 1/64 <= 1/(4*3**2)
    for t in range(1, 257):
        nxt = [0]*(len(p)+1)
        for j, mass in enumerate(p):
            nxt[j] += 99*mass
            nxt[j+1] += (96 if j == 0 else 64)*mass
            if j:
                nxt[j-1] += 32*mass
        p = nxt
        assert sum(p) == 195**t
        if t % 2 == 0:
            assert p[0] <= 192**t
        if t in (2, 8, 32, 128, 256):
            print(f'{t//2:3d}    {p[0]/192**t:13.9f}')


if __name__ == '__main__':
    n = 5
    pairs = list(combinations(range(n), 2))
    sets = masks(n)
    for code in range(1 << len(pairs)):
        graph = np.zeros((n, n), dtype=np.int64)
        for i, (v, w) in enumerate(pairs):
            if code >> i & 1:
                graph[v, w] = graph[w, v] = 1
        test(graph, sets)
    print('All 1024 labelled simple graphs on five vertices.')
    print(CHECKS['sets'], 'marked subsets with parameters.')
    print(CHECKS['positive'], 'nonempty geometric lower witnesses.')
    print(CHECKS['paired'], 'paired upper bounds,', CHECKS['nontrivial'],
          'individual bounds strictly below one.')
    print(CHECKS['different'], 'different diagonal and trace optima.')
    cubic_tree()
    print('Exact diagonal, trace and witness comparisons passed.')
