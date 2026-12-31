"""Verify the entropy certificate without taking numerical logarithms.

Enumerate the six-report law on K4 for small balanced channels and all
orientations. Separately recover kappa from two lag matrices with private
symbol permutations. No spatial calibration, rank or edge labels are given
to that calculation. The line-graph step is tested by clock_slots.py.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product, permutations, combinations
from functools import lru_cache

EDGES = tuple(combinations(range(4), 2))


@lru_cache(None)
def factors(n):
    assert n > 0
    ds = Counter()
    j = 2
    while j*j <= n:
        while n % j == 0:
            ds[j] += 1
            n //= j
        j += 1
    if n > 1:
        ds[n] += 1
    return ds


def log_add(vec, weight, x):
    for sign, n in [(1, x.numerator), (-1, x.denominator)]:
        for p, exp in factors(n).items():
            vec[p] += weight*sign*exp


def lag(pi, chan, mu, retention, left, right):
    """Integrate over the two independent endpoint transitions."""
    n = len(pi)
    m = len(mu)
    mat = [[F(0)]*m for _ in range(m)]
    def transition(x, z):
        return retention*(x == z)+(1-retention)*pi[z]
    for x, z, u, v in product(range(n), repeat=4):
        w = pi[x]*pi[z]*transition(x, u)*transition(z, v)
        for i in chan[x, z]:
            for j in chan[u, v]:
                mat[left[i]][right[j]] += w/(len(chan[x, z])*len(chan[u, v]))
    rows, cols = list(map(sum, mat)), list(map(sum, zip(*mat)))
    assert sum(rows) == 1
    cov = [[mat[i][j]-rows[i]*cols[j] for j in range(m)] for i in range(m)]
    # In a common alphabet the standardized cross-covariance is positive
    # semidefinite. The maximum over admissible permutations is its trace.
    return max(sum(cov[i][p[i]]/rows[i] for i in range(m))
               for p in permutations(range(m))
               if all(rows[i] == cols[p[i]] for i in range(m)))


def middle(pi, chan, mu, edges):
    law = Counter()
    for x in product(range(len(pi)), repeat=4):
        w = pi[x[0]]*pi[x[1]]*pi[x[2]]*pi[x[3]]
        possible = [chan[x[i], x[j]] for i, j in edges]
        for s in possible:
            w /= len(s)
        for ys in product(*possible):
            law[ys] += w
    assert sum(law.values()) == 1
    # Coefficients of log(prime) in 6 H(mu) - H(joint).
    out = Counter()
    for p in mu:
        log_add(out, -6*p, p)
    for p in law.values():
        log_add(out, p, p)
    return out


def cases():
    yield "hidden split", (F(1,2), F(1,3), F(1,6)), lambda x,z: (int((x==0) != (z==0)),), True
    yield "binary erasure", (F(1,2),)*2, lambda x,z: (x ^ z, 2), False
    yield "unequal letters", (F(1,2),)*2, lambda x,z: (0, 1, 1) if x == z else (2,), True
    yield "different bits", (F(1,4),)*4, lambda x,z: (x//2 ^ (z % 2),), False
    yield "four-state twist", (F(1,4),)*4, lambda x,z: (z ^ (0, 2, 3, 1)[x],), False
    yield "ternary sum", (F(1,3),)*3, lambda x,z: ((x+z) % 3,), False
    yield "ternary difference", (F(1,3),)*3, lambda x,z: ((z-x) % 3,), True


if __name__ == "__main__":
    for name, pi, channel, expected in cases():
        states = range(len(pi))
        chan = {(i,j): channel(i,j) for i in states for j in states}
        letters = range(max(max(x) for x in chan.values())+1)
        w = {(i,j,y): F(chan[i,j].count(y), len(chan[i,j]))
             for i, j, y in product(states, states, letters)}
        mu = [sum(pi[i]*w[i,0,y] for i in states) for y in letters]
        assert min(mu) > 0
        for y in letters:
            for i in states:
                assert sum(pi[j]*w[i,j,y] for j in states) == mu[y]
                assert sum(pi[j]*w[j,i,y] for j in states) == mu[y]
        p = list(letters)
        a = lag(pi, chan, mu, F(2,3), p[::-1], p[1:]+p[:1])
        b = lag(pi, chan, mu, F(4,9), p, p[::-1])
        k = 1+a*a/b
        assert k == sum(pi[i]*pi[j]*z*z/mu[y] for (i,j,y), z in w.items())
        passes = 0
        for word in product((1, -1), repeat=6):
            e = [pair[::d] for d, pair in zip(word, EDGES)]
            diff = middle(pi, chan, mu, e)
            log_add(diff, -3, k)
            ok = not any(diff.values())
            assert ok == expected
            passes += ok
        print(f"{name:<19} kappa={str(k):>3}   passing orientations {passes:2d}/64")
    print("All 448 exact total-correlation tests agree.")
