"""Exact rational certificates for the 32-release covariance.

Uses an LDL^T decomposition. No floating-point numbers enter the assertions.
"""

from fractions import Fraction as Q
from math import comb


def covariance(n, common):
    c = [Q(comb(2*j, j), 4**j) for j in range(n)]
    h = sum(t*t for t in c)
    k = [[Q(1) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i):
            gram = sum(c[t-i]*c[t-j] for t in range(i, n))
            k[i][j] = k[j][i] = common+(1-common)*gram/h
    return k


def ldl(k):
    n = len(k)
    lower = [[Q(i == j) for j in range(n)] for i in range(n)]
    diag = []
    for i in range(n):
        for j in range(i+1):
            residual = k[i][j]-sum(lower[i][t]*lower[j][t]*diag[t] for t in range(j))
            if i == j:
                assert residual > 0
                diag.append(residual)
            else:
                lower[i][j] = residual/diag[j]
    return lower, diag


def energies(lower, diag, cut):
    x = []
    for i, row in enumerate(lower):
        x.append(Q(i < cut)-sum(a*b for a, b in zip(row[:i], x, strict=True)))
    return [v*v/d for v, d in zip(x, diag, strict=True)]


def enclose(x, scale=10**9):
    lo = x*scale//1
    assert Q(lo, scale) <= x < Q(lo+1, scale)
    return lo, lo+1


def certify(common):
    n = 32
    lower, diag = ldl(covariance(n, common))
    survivor = energies(lower, diag, n)
    r = sum(survivor)
    b = j = 0
    for cut in range(1, n+1):
        col = energies(lower, diag, cut)
        assert col[:cut] == survivor[:cut]
        b = max(b, sum(col[cut:]))
        j = max(j, sum(col))
    if common == 0:
        assert j < Q(406, 100)
        assert max(j, 2*r) < Q(812, 100)
    elif common == Q(1, 4):
        assert r < Q(2301, 1000)
        assert b < Q(3267, 1000)
        assert j < Q(4844, 1000)
        assert max(j, 2*r) < 5
        # A strict lower bound from log(2) = 2 atanh(1/3).
        log_lower = 2*sum(Q(1, (2*i+1)*3**(2*i+1)) for i in range(6))
        assert log_lower > Q(6931, 10000)
        for price, bound in ((r, 362), (b, 513), (j, 761)):
            assert price*(2-Q(1, 24))/(180*log_lower) < Q(bound, 10000)
    else:
        raise ValueError("unrecognized example")
    print("common variance", common)
    print("quantity lower upper_exclusive (units of 10^-9)")
    for name, value in (("survivor", r), ("post_deletion", b), ("joint", j)):
        print(name, *enclose(value))



if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    certify(Q(0))
    certify(Q(1, 4))
