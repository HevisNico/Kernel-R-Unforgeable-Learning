"""Independent finite checks for 'How rare is a reliable record?'.

Python 3.10+ standard library. Run with assertions enabled.
Reported probability brackets use rationals with analytic remainder bounds.
The secondary stress tests use floating point for log and exponential terms.
"""
from fractions import Fraction as F
from itertools import combinations
from math import cosh, exp, expm1, fsum, isclose, log, log1p, sinh, sqrt
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O")

GRID = 10**55


def outward(low, high):
    assert low <= high
    return F((low*GRID)//1, GRID), -F((-high*GRID)//1, GRID)


def small_log(x):
    """For 1 <= x <= 2, bound the atanh series after 64 terms."""
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    w = z
    lower = F(0)
    for i in range(64):
        lower += 2*w/(2*i+1)
        w *= z*z
    return outward(lower, lower + 2*w/(129*(1-z*z)))


LOG2 = small_log(F(2))


def ln_bounds(x):
    x = F(x)
    assert x > 0
    k = 0
    while x < 1:
        x *= 2
        k -= 1
    while x >= 2:
        x /= 2
        k += 1
    lo, hi = small_log(x)
    return lo + min(k*y for y in LOG2), hi + max(k*y for y in LOG2)


def exp_bounds(x):
    """Positive Taylor terms through 96, then a geometric upper bound."""
    x = F(x)
    assert 0 <= x <= 10
    w = val = F(1)
    for i in range(1, 97):
        w *= x/i
        val += w
    return outward(val, val + (w*x/97)/(1-x/98))


def bracket(name, logs, lo, hi):
    assert ln_bounds(lo)[1] < logs[0] <= logs[1] < ln_bounds(hi)[0]
    print(f"{name}: {lo} < bound < {hi}")


def certificate():
    r, q, delta = F(4, 5), F(16, 25), F(4, 5)
    L, U = ln_bounds(r)
    a, b = LOG2
    # Baseline log bound is ln(2) - [ln(2) - H(.1)] / q^10.
    f = [z + F(1, 10)*x + F(9, 10)*y for z, x, y in
         zip(LOG2, ln_bounds("0.1"), ln_bounds("0.9"))]
    bracket("Entropy only", (a-f[1]/q**10, b-f[0]/q**10),
            "2.73151784091553e-14", "2.73151784091554e-14")
    logs = [(4*s-1)*(1+q**(s-10)) for s in range(11)]
    assert max(range(11), key=logs.__getitem__) == 3
    bracket("Integer split s=3", (logs[3]*L, logs[3]*U),
            "4.96278461861055e-26", "4.96278461861056e-26")
    # Keep the two signs apart. The exponent is irrational at this split.
    s = F(217, 100)
    z0 = 1+exp_bounds(-2*(10-s)*U)[0]
    z1 = 1+exp_bounds(-2*(10-s)*L)[1]
    bracket("Two signs s=2.17", (a+z1*((4*s-1)*L-b/2), b+z0*((4*s-1)*U-a/2)),
            "8.70398806415173e-31", "8.70398806415174e-31")
    # Two final spectral steps and eight earlier entropy steps.
    v, t = q**8, F(281, 50)
    low, high = exp_bounds(t)
    cond = v*((low-1/low)/2-t)
    assert cond > F(359, 100)
    m0, m1 = outward(1+v*((low+1/high)/2-1), 1+v*((high+1/low)/2-1))
    i0, i1 = delta*t-ln_bounds(m1)[1], delta*t-ln_bounds(m0)[0]
    assert i0 > 0
    elo, ehi = i0/(q**8*b)-1, i1/(q**8*a)-1
    assert F("148.4617529") < elo <= ehi < F("148.4617530")
    bracket("KL and variance t=5.62", (a-i1/q**8, b-i0/q**8),
            "2.03497542156275e-45", "2.03497542156276e-45")
    print("Certified: v(sinh(t)-t) > 3.59 and -log2(bound) > 148.4617529.")


def counterexample():
    p, score = F(1, 100), F(2, 3)
    a = (1-p)*score-p
    v = p*(1-p)*(score+1)**2/(1-a*a)
    assert a == F(13, 20) and v == F(1, 21)
    low, high = exp_bounds(6)
    assert v*((low-1/low)/2-6) > 1
    assert 1+v*((high+1/low)/2-1) < 11
    z = exp_bounds(10)[0]
    assert 1+2*p*(1-p)*((z+1/z)/2-1) > 14**2
    print("Common-tilt counterexample certified: geometric mean > 14, benchmark < 11.")


def three_points():
    """Both exponential tilts of the proposed witness, including low t."""
    count = 0
    for v in (1e-5, .001, .01, .64**8, .2, .5, .8, 1.):
        for t in (.1, 1., 2., 4., 5.62, 8., 10., 14.):
            x = (-1, 0, 1)
            ref = (v/2, 1-v, v/2)
            m = 1+v*(cosh(t)-1)
            delta = v*sinh(t)/m
            for sign in (-1, 1):
                law = [a*exp(sign*t*z)/m for a, z in zip(ref, x)]
                cost = sum(a*log(a/b) for a, b in zip(law, ref) if a)
                assert abs(sum(law)-1) < 1e-10
                assert abs(sign*(law[2]-law[0])-delta) < 1e-10
                assert abs(cost-(t*delta-log(m))) < 1e-10
                count += 1
    print(f"Three-point tilted laws: {count} normalization, bias and cost checks.")


def g(t, z):
    if abs(t*z) < .001:
        x = t*z
        return t*t*(.5+x*(1/6+x*(1/24+x*(1/120+x/720))))
    return (expm1(t*z)-t*z)/(z*z)


def skew():
    """Bias-compensation argument on pointwise grids and random laws."""
    checks = 0
    for t in (.1, .7, 1.5, 2., 3., 4., 5.62, 8., 12.):
        f, h = g(t, 1), g(t, -1)
        for i in range(200):
            a = i/200
            r = (1-a)/(1+a)
            u, w = g(t, -r), g(t, -1/r)
            b = (u-w)/(2*f-u-w)
            assert -1e-10 <= b <= a+1e-10
            assert (1-a*a)*(u+w) <= 2*(1+a*a)*h+1e-9
            assert (1-a*a)*(u-w) <= 4*a*h+1e-9
            limit = (1-b)*f+(1+b)*u
            assert isclose(limit, (1-b)*w+(1+b)*f, rel_tol=1e-9)
            for k in range(41):
                y = k/20-1
                val = (1-b)*g(t, (y-a)/(1-a))+(1+b)*g(t, (a-y)/(1+a))
                assert val <= limit+1e-9*max(1, limit)
                checks += 1
    print(f"Skewed endpoint inequalities: {checks} grid evaluations.")
    rng = Random(107021)
    passed = 0
    for _ in range(12000):
        x = [-1., 1.] + [rng.uniform(-1, 1) for _ in range(3)]
        weights = [10**rng.uniform(-4, 0) for _ in x]
        p = [z/sum(weights) for z in weights]
        a = fsum(b*y for b, y in zip(p, x))
        v = fsum(b*(y-a)**2 for b, y in zip(p, x))/(1-a*a)
        t = rng.uniform(2.2, 14.)
        if v*(sinh(t)-t) < 1:
            continue
        def mgf(sign):
            return fsum(b*exp(t*sign*(y-a)/(1-sign*a)) for b, y in zip(p, x))
        lhs = fsum((1-s*a)*log(mgf(s))/2 for s in (1, -1))
        moment = 1+v*(cosh(t)-1)
        gap = max(a**4/24, 2*(v*(sinh(t)-t)-1)*a*a/(3*moment))
        assert lhs+gap <= log(moment)+1e-9
        passed += 1
    print(f"Random five-point laws meeting the tilt condition: {passed}.")


def experiment():
    """Enumerate every disjoint pair of equal-sized sets on eight states."""
    states = range(8)
    # A permutation followed by additive even-parity masking of d sites.
    # This map preserves uniformity but need not commute with the noise.
    perm = (1, 6, 2, 4, 0, 7, 5, 3)
    assert sorted(perm) == list(states)
    tests = 0
    for d in (2, 3):
        masks = [z for z in range(2**d) if z.bit_count() % 2 == 0]
        if d == 2:
            masks += [z+4 for z in masks]
        for den in (4, 10, 20):
            q = (1-2/den)**2
            def ways(z):
                return (den-1)**(3-z.bit_count())
            k = [[sum(ways(perm[x] ^ m ^ y) for m in masks) for y in states]
                 for x in states]
            mass = len(masks)*den**3
            assert all(sum(col) == mass for col in zip(*k))
            for row in k:
                for s in states:
                    if 0 < s.bit_count() < d:
                        assert sum(z*(-1)**((i&s).bit_count()) for i, z in enumerate(row)) == 0
            P = [[int(x == y) for y in states] for x in states]
            for T in (1, 2, 3, 4):
                P = [[sum(a*b for a, b in zip(row, col)) for col in zip(*k)]
                     for row in P]
                for n in range(1, 5):
                    alpha = n/4
                    limits = []
                    for s in [j/4 for j in range(4*T+1)]:
                        B = 1+q**(s-T)
                        limits.append(q**(d*s/2)*(2/alpha)**(1/B)/sqrt(2))
                        limits.append(q**(d*s/2)*alpha**(-1/B))
                    for j in range(1, T+1):
                        v = q**(d*j)
                        for t in (2., 3., 4., 5.62, 8., 14.):
                            if v*(sinh(t)-t) >= 1:
                                limits.append((q**(T-j)*log(2/alpha)+log1p(v*(cosh(t)-1)))/t)
                    bound = min(limits)
                    for left in combinations(states, n):
                        rest = [x for x in states if x not in left]
                        for right in combinations(rest, n):
                            diff = sum(abs(sum(P[i][y] for i in left)-sum(P[i][y] for i in right))
                                       for y in states)
                            bias = F(diff, 2*n*mass**T)
                            assert float(bias) <= bound+1e-10
                            tests += 1
    print(f"Exact Bayes biases compared to the envelopes: {tests} selections and kernels.")


def figure():
    # Order of the columns matches the legend, except for the baseline.
    print("Chart: final steps, KL-variance, two signs, direct (bits).")
    r, q, d, delta = .8, .64, 4, .8
    for j in range(1, 11):
        v = q**(d*j)
        t = log((delta*(1-v)+sqrt(delta**2*(1-v)**2+v*v*(1-delta**2))) / (v*(1-delta)))
        assert v*(sinh(t)-t) >= 1
        eta = q**(10-j)
        crit = (t*delta-log1p(v*(cosh(t)-1)))/(eta*log(2))-1
        B = 1+1/eta
        direct = B*log(delta/r**(d*j))/log(2)
        print(f"{j:2d} {crit:.3f} {direct+B/2-1:.3f} {direct:.3f}")


if __name__ == "__main__":
    certificate()
    counterexample()
    three_points()
    skew()
    experiment()
    figure()
