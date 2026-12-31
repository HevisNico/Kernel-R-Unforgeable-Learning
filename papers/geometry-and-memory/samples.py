"""Independent checks for Theorem 6. No simulation is used to get test risks."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, log1p, log, sqrt

import numpy as np
from scipy.stats import binom

SIGNS = (-1, 1)


def triangle(rho):
    law = defaultdict(F)
    for x, y, z, i, j, k in product(SIGNS, repeat=6):
        a, b, c = (x*y, x*i), (y*z, y*j), (x*z, x*k)
        law[a, b, c] += (1 + rho*i)*(1 + rho*j)*(1 + rho*k)/64
    assert sum(law.values()) == 1
    return law


def aligned(key):
    a, b, c = key
    assert a[0]*b[0] == c[0]
    return a[1] == b[1]*a[0] == c[1]


def exact_check(rho, null):
    alt = triangle(rho)
    assert alt.keys() == null.keys() and len(alt) == 32
    chi = F(0)
    for key, p in alt.items():
        lr = p/null[key]
        assert lr == 1 + (3 if aligned(key) else -1)*rho**2
        chi += (lr - 1)**2 * null[key]
    assert chi == 3*rho**4
    q0, q1 = F(1, 4), (1 + 3*rho**2)/4
    assert sum(v for key, v in alt.items() if aligned(key)) == q1
    for n in (1, 2, 5, 16, 64):
        ratio, tv = F(0), F(0)
        for k in range(n+1):
            p, q = (comb(n, k)*r**k*(1-r)**(n-k) for r in (q0, q1))
            ratio += (q-p)**2/p
            tv += abs(q-p)/2
        assert ratio == (1+chi)**n - 1 and 4*tv**2 <= ratio
        assert abs(bayes_risk(n, float(rho)) - float((1-tv)/2)) < 1e-12


def bayes_risk(n, rho):
    # The likelihood ratio is increasing in the aligned count.
    a, b = log1p(-rho*rho), log1p(3*rho*rho)
    k = int(-n*a/(b-a))
    return (binom.sf(k, n, 0.25) + binom.cdf(k, n, (1+3*rho*rho)/4))/2


def required(rho):
    left, right = 0, 1
    while bayes_risk(right, rho) > 0.1:
        left, right = right, right*2
    while right-left > 1:
        m = (right+left)//2
        if bayes_risk(m, rho) <= 0.1:
            right = m
        else:
            left = m
    assert bayes_risk(right, rho) <= 0.1 < bayes_risk(right-1, rho)
    return right


def hell(p, q):
    return np.linalg.norm(np.sqrt(p)-np.sqrt(q))


def entropy(p):
    z = p[p > 0]
    return -np.dot(z, np.log2(z))


def defects(t):
    j = max(hell(m, np.outer(m.sum(1), m.sum(0)))
            for m in (t.sum(0), t.sum(1)))
    d = max(0., 1-entropy(t.sum((0, 1)))-entropy(t.sum(2))+entropy(t))
    return j, d


def check_bounds():
    # Finite examples of the deterministic plug-in inequalities, including
    # a law with a positive joint deficit and a law with zero marginal cells.
    rng = np.random.default_rng(20261229)
    errors = 0
    count = 0
    for rho in (F(0), F(1, 4), F(1, 2), None):
        p = np.zeros((4, 4, 4))
        labels = list(product(SIGNS, repeat=2))
        if rho is None:
            p[:2, :2, :2] = 1/8
        else:
            for key, value in triangle(rho).items():
                p[tuple(map(labels.index, key))] = float(value)
        j, d = defects(p)
        assert abs(d - (rho is None)) < 1e-12
        for n in (100, 10000, 1000000):
            xi = sqrt(64/(0.1*n))
            draws = rng.multinomial(n, p.ravel(), size=64).reshape(-1, 4, 4, 4)
            for counts in draws:
                empirical = counts/n
                h = hell(empirical, p)
                j1, d1 = defects(empirical)
                assert abs(j1-j) <= 3*h + 1e-12
                assert abs(d1-d) <= 48*h/log(2) + 1e-12
                errors += int(h > xi)
                count += 1
    print(f"{count} seeded plug-in checks. {errors} confidence events missed.")
    print("The sampled checks illustrate the inequalities, not their coverage proof.")


if __name__ == "__main__":
    null = triangle(F(0))
    print("Simple binary alternatives. Equal-prior Bayes error at most 0.10.")
    print("rho      least n        n*rho^4    ratio")
    prev = None
    for denominator in (2, 4, 8, 16, 32, 64):
        rho = F(1, denominator)
        exact_check(rho, null)
        n = required(float(rho))
        ratio = "-" if prev is None else f"{n/prev:.3f}"
        print(f"{str(rho):<8}{n:>8}        {float(n*rho**4):.6f}  {ratio:>7}")
        prev = n
    print("30 exact product-divergence and small-sample risk comparisons passed.")
    check_bounds()
