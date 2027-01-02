"""Two simultaneous traces and unsupervised next-observation prediction.

All inequalities and recurrences use integers or fractions. Python 3.10+.
This standard-library test has no checkpoint, target vocabulary or data files.
"""
from fractions import Fraction as Q
from math import lcm
from random import Random


I = ((1, 0), (0, 1))
ZERO = ((0, 0), (0, 0))
A, R, D = Q(4, 5), Q(9, 10), Q(3, 4)


def mul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col))
                       for col in zip(*b)) for row in a)


def add(a, b):
    return tuple(tuple(x+y for x, y in zip(row, other))
                 for row, other in zip(a, b))


def scale(a, k):
    return tuple(tuple(x*k for x in row) for row in a)


def det(a):
    (w, x), (y, z) = a
    return w*z-x*y


def inv(a):
    (w, x), (y, z) = a
    return scale(((z, -x), (-y, w)), Q(1)/det(a))


def denominator(m):
    return lcm(*(x.denominator for row in m for x in row))


def integer(m, d):
    assert d % denominator(m) == 0
    return tuple(tuple(int(x*d) for x in row) for row in m)


def fit(a, r, d, k=None):
    """Population transition, or its kth gradient iterate by the mode formula."""
    S = ((d, 1-d), (1-d, d))
    B = ((a+r, -a*r), (1, 0))
    beta = 1-(2*d-1)**2*(1-a)*(1-r)/((1+a)*(1+r))
    delta = 0 if k is None else beta**k
    M = add(I, scale(((1, -1), (-1, 1)), -Q(1, 2)*delta))
    return mul(mul(S, mul(B, M)), inv(S))


def observed_gradient(a, r, d, steps):
    """Independently apply every gradient step using observable moments.

    Clear denominators once. N / m is the current 2 by 2 matrix.
    """
    S = ((d, 1-d), (1-d, d))
    c = (a+r)/(1+a*r)
    c2 = (a+r)*c-a*r
    cov = mul(mul(S, ((1, c), (c, 1))), S)
    lag = mul(mul(S, ((c, c2), (1, c))), S)
    rate = 1/(cov[0][0]+cov[0][1])
    residual = add(I, scale(cov, -rate))
    drive = scale(lag, rate)
    den = lcm(denominator(residual), denominator(drive))
    residual = integer(residual, den)
    drive = integer(drive, den)
    N, m = ZERO, 1
    for t in range(1, max(steps)+1):
        N, m = add(mul(N, residual), scale(drive, m)), m*den
        if t in steps:
            assert N == integer(fit(a, r, d, t), m)
    return mul(lag, inv(cov))


def first_change(w, alpha, beta, limit):
    """Track report minus old and report minus every other token.

    Each row starts with mass alpha or beta on the old token. Multiplying
    both rows by a common positive number leaves every comparison intact.
    """
    W = integer(w, denominator(w))
    d = ((1-2*alpha, 1-alpha), (1-2*beta, 1-beta))
    d = integer(d, denominator(d))
    first = [None, None]
    for n in range(limit+1):
        for j in (0, 1):
            assert d[j][1] > 0
            if d[j][0] > 0:
                if first[j] is None:
                    first[j] = n
            else:
                assert d[j][0] < 0 and first[j] is None
        if all(x is not None for x in first):
            break
        d = mul(W, d)
    return tuple(first)


def certify(w, alpha, beta):
    """Exact eventual sign test for two arbitrary contaminated observations.

    For margin h_n and roots L > l > 0, the sign of h_1-l*h_0 is
    the sign of the leading coefficient. A zero would require a separate
    tie analysis. None of the numerical examples here falls on that boundary.
    """
    W = integer(w, denominator(w))
    tr = W[0][0]+W[1][1]
    disc = tr**2-4*det(W)
    assert tr > 0 and disc > 0 and det(W) > 0
    assert (2*denominator(w)-tr) > 0 and (2*denominator(w)-tr)**2 > disc
    x = ((1-2*alpha, 1-alpha), (1-2*beta, 1-beta))
    x = integer(x, denominator(x))
    y = mul(W, x)
    signs = []
    for i in (0, 1):
        row = []
        for j in (0, 1):
            a, b = 2*y[i][j]-tr*x[i][j], x[i][j]
            # Sign of a + b*sqrt(disc), entirely by integer comparisons.
            if a*b >= 0:
                assert a or b
                row.append(a+b > 0)
            else:
                assert a*a != b*b*disc
                row.append((a > 0) == (a*a > b*b*disc))
        signs.append(tuple(row))
    return tuple(signs)


def empirical(transitions):
    """Fit a full matrix from a single finite stream of simultaneous readings."""
    rng = Random(179)
    y, x = 1, 0
    unit = 10**9
    cov = lag = ZERO
    prev = None
    for t in range(transitions+257):
        if rng.randrange(20) == 0:
            y = -y
        old, x = x, (4*x+unit*y+2)//5
        now = ((3*x+old,), (x+3*old,))
        if t > 256:
            cov = add(cov, mul(prev, tuple(zip(*prev))))
            lag = add(lag, mul(now, tuple(zip(*prev))))
        prev = now
    assert det(cov) > 0
    return mul(lag, inv(cov))


def main():
    a, r, d = A, R, D
    s, q = 2*a-1, a+r+a*r
    beta = 1-(2*d-1)**2*(1-a)*(1-r)/((1+a)*(1+r))
    assert beta == Q(683, 684) and (r-s)/(q-s) == Q(15, 91)
    assert beta**1232 > Q(15, 91) > beta**1233
    opt = observed_gradient(a, r, d, (1, 2, 100, 1232, 1233))
    assert opt == fit(a, r, d)
    print("Population. beta = 683/684. Cut = 15/91. First training update = 1233.")
    print("All four gradient entries checked from observation covariances.")
    u, v = 1-d*(1-a), 1-(1-d)*(1-a)
    assert (u, v) == (Q(17, 20), Q(19, 20))
    success = ((True, True),)*2
    failure = ((False, True),)*2
    print("Training updates | first permanent internal step, fast and slow")
    for k, expected in ((1232, None), (1233, (18, 18)), (1234, (16, 16)),
                        (1333, (7, 7)), (None, (3, 4))):
        w = fit(a, r, d, k)
        assert w[0][1] < 0 and w[1][1] < 0
        assert certify(w, u, v) == (success if expected else failure)
        label = "optimum" if k is None else str(k)
        if expected is None:
            print(label, "| never never")
        else:
            assert first_change(w, u, v, 25) == expected
            print(label, "|", *expected)

    assert certify(fit(a, Q(1, 2), d), u, v) == failure
    boundary = fit(a, s, d)
    old_margin = ((1-2*u,), (1-2*v,))
    assert mul(boundary, old_margin) == scale(old_margin, s)
    print("Control. At r = 1/2 or r = 3/5 neither sensor ever switches.")
    # Different test mixtures. Both sensors still favour the old token at entry.
    for left, right, expected in ((Q(7, 10), Q(9, 10), success),
                                  (Q(9, 10), Q(91, 100), failure)):
        signs = certify(opt, left, right)
        assert signs == expected
        print("Old weights", left, right, "|",
              "both recover" if signs == success else "neither recovers")
    w = empirical(20000)
    print("Empirical fit, 20000 transitions.")
    for row in w:
        print(" ".join(f"{float(value):.6f}" for value in row))
    assert certify(w, u, v) == success
    first = first_change(w, u, v, 25)
    assert first == (3, 4)
    print("First permanent switch", *first)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
