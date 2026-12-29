"""Finite tests of the uniform gap argument. Python 3, standard library only.

Transfer matrices and posterior tables are kept as unnormalized integers.
The determinant, trace bound and Bayes comparisons use exact arithmetic.
Roots in the expectation and skew estimates use floating point.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import fsum, prod, sqrt

TOL = 1e-10
checks = Counter()


def det(m):
    if len(m) == 2:
        (a, b), (c, d) = m
        return a*d - b*c
    if len(m) == 3:
        (a, b, c), (d, e, f), (g, h, i) = m
        return a*(e*i - f*h) + b*(f*g - d*i) + c*(d*h - e*g)
    return sum((-1)**j * x * det([r[:j] + r[j+1:] for r in m[1:]])
               for j, x in enumerate(m[0]) if x)


def mm(m, n):
    cols = list(zip(*n))
    return [[sum(a*b for a, b in zip(row, col)) for col in cols] for row in m]


def posterior(m):
    # A and B are masses of correct guesses without and with the root.
    cols = list(map(sum, zip(*m)))
    q, d = len(m), abs(det(m))
    a, b = max(cols), sum(map(max, m))
    hit = {row.index(max(row)) for row in m}
    if len(hit) < q:
        checks["repeat"] += 1
        assert b <= sum(cols[j] for j in hit) <= (q-1)*a
    else:
        checks["distinct"] += 1
        # The eigenvalue argument gives even this stronger polynomial bound.
        assert (b - (q-1)*a)*a**(q-1) <= d
    assert max(0, b - (q-1)*a)**q <= d <= a**q
    if not d:
        checks["singular"] += 1
        assert b <= sum(cols) - min(cols)
    return a, b, d


def raw_tables():
    for q, levels in ((2, 5), (3, 3), (4, 2)):
        for t in product(range(levels), repeat=q*q):
            posterior([t[j:j+q] for j in range(0, len(t), q)])
    print("Integer tables. Row maxima use repeated or distinct columns.")
    print("Total", checks["repeat"] + checks["distinct"],
          " repeated", checks["repeat"], " distinct", checks["distinct"],
          " singular", checks["singular"])


def star(p, w, scale):
    # w[y][x][z] counts reports y given x,z out of 'scale' possibilities.
    # A leaf points to its known neighbour. Partition the letters using
    # the optimal source estimate when that neighbour is a prior mode.
    q, n, r = len(p), sum(p), p.index(max(p))
    m, floor = F(p[r], n), F(min(p), n)
    reverse = 1 - sum(p[z]*max(p[x]*u[x][z] for x in range(q))
                      for z in range(q) for u in w)/F(n*n*scale)
    pick = [max(range(q), key=lambda x: p[x]*u[x][r]) for u in w]
    tails = [[sum(p[z]*u[x][z] for z in range(q)) for u in w] for x in range(q)]
    root = sum(max(p[x]*row[i]*row[j] for x, row in enumerate(tails))
               for i, j in product(range(len(w)), repeat=2))/F(n**3*scale**2)
    a = [sum(v for v, g in zip(tails[r], pick) if g == x)/F(n*scale)
         for x in range(q)]
    t = [sum(u[x][r] for u, g in zip(w, pick) if g == x)/F(scale) for x in range(q)]
    assert sum(a) == 1
    assert m*sum(F(v, n)*(1-h) for v, h in zip(p, t)) <= reverse
    excess = sum(max(0, F(v, n)*m*m*h*h - m*b*b) for v, h, b in zip(p, t, a))
    assert excess <= root - m
    eps = max(0, (root-m)/3, 3*reverse/8)
    gap = sum(sqrt(m*v/n) for v in p) - 1
    assert sqrt(floor/m)*(q*m-1)/2 <= gap + TOL
    assert gap <= sqrt(3*q*eps/m) + sqrt(q*reverse) + TOL
    assert sqrt(floor)*(q*m-1) <= 7*sqrt(q*eps) + TOL
    checks["stars"] += 1
    checks["skew"] += min(p) < max(p)
    checks["positive"] += excess > TOL
    return eps


def audit(p, w, length):
    n, q = sum(p), len(p)
    m, geo = F(max(p), n), prod(p)**(1/q)/n
    scale = sum(u[0][0] for u in w)
    assert all(sum(u[x][z] for u in w) == scale for x, z in product(range(q), repeat=2))
    eps = star(p, w, scale)
    base = n*scale
    t = [[[v*p[j] for j, v in enumerate(row)] for row in u] for u in w]
    d = [abs(det(u)) for u in t]
    balanced = True
    for u, h in zip(t, d):
        rows = list(map(sum, u))
        assert h <= prod(rows) and prod(rows)*q**q <= sum(rows)**q
        balanced &= (len(set(rows)) == 1 and
                     all(sum(v > 0 for v in line) <= 1 for line in u + list(zip(*u))))
    k = sum(h**(1/q) for h in d)/base
    assert k <= 1 + TOL and (abs(k-1) < TOL) == balanced
    assert not balanced or min(p) == max(p)
    initial = [[v*int(x == z) for z in range(q)] for x, v in enumerate(p)]
    total = n*base**length
    a, b = [0]*(length+1), [0]*(length+1)
    moments = [[] for _ in a]
    weight = 0
    for word in product(range(len(w)), repeat=length):
        # The suffix likelihood given X_i is computed backwards.
        suffix = [[1]*q]
        for y in reversed(word):
            suffix.append([sum(v*h for v, h in zip(row, suffix[-1])) for row in t[y]])
        prefix, factor = initial, prod(p)
        for i in range(length+1):
            tail = suffix[length-i]
            joint = [[v*h for v, h in zip(row, tail)] for row in prefix]
            u, v, h = posterior(joint)
            assert h == factor*prod(tail)
            a[i] += u
            b[i] += v
            moments[i].append(h**(1/q)/total)
            if i == 0:
                mass = sum(map(sum, joint))
                weight += mass
            else:
                assert sum(map(sum, joint)) == mass
            if i == length:
                break
            checks["suffix"] += 0 < i < length and mass > 0 and len(set(tail)) > 1
            prefix = mm(prefix, t[word[i]])
            factor *= d[word[i]]
    assert weight == total
    for i, values in enumerate(moments):
        cap = geo*k**i
        avg = fsum(values)
        assert avg <= cap + TOL
        assert b[i]/total <= (q-1)*a[i]/total + avg + TOL
        if i == length:
            assert abs(avg - cap) <= TOL
        checks["moments"] += 1
        checks["strict"] += 0 < i < length and avg < cap-TOL
    # Finite lower bounds on the raw worst discrepancy. The extra 5/3
    # vertices per path account for the cubic core and subdivision vertices.
    path_gain = F(sum(a), total*(length+1)) - m
    comb_loss = (length - F(sum(b[1:]), total))/(length+F(5, 3))
    eps = max(eps, path_gain, comb_loss)
    remainder = ((q-1+5/3)*eps + geo*sum(k**i for i in range(1, length+1)))/length
    assert 1-(q-1)*m <= q*eps + remainder + TOL
    assert 1 <= q*q*eps + 7*(q-1)*sqrt(q*eps*n/min(p)) + q*remainder + TOL
    return k, geo*k**length, float(eps/(1-m))


def integer_channels():
    for q, scale, priors in ((2, 2, [(1, 1), (1, 2), (5, 1)]),
                             (3, 1, [(1, 1, 1), (1, 2, 4)])):
        for t in product(range(scale+1), repeat=q*q):
            w = [[t[j:j+q] for j in range(0, len(t), q)],
                 [tuple(scale-v for v in t[j:j+q]) for j in range(0, len(t), q)]]
            for p in priors:
                audit(p, w, 3)
    print("Binary-output channels and priors. All paths of length three.")
    print("Cases", checks["stars"], " skew priors", checks["skew"],
          " positive star witnesses", checks["positive"])
    print("Moment checks", checks["moments"], " strict interior bounds", checks["strict"])
    print("Feasible word-position pairs with nonconstant suffix", checks["suffix"])
    assert checks["strict"] and checks["positive"] and checks["suffix"]


def examples():
    # Comparing a pure difference, erasure, noisy edge, biased prior,
    # and a channel whose second coordinate is a noisy source reading.
    diff = [[[int(x ^ z == y) for z in range(2)] for x in range(2)] for y in range(2)]
    erase = [[[7*v for v in row] for row in u] for u in diff] + [[[1, 1], [1, 1]]]
    noisy = [[[1+6*v for v in row] for row in u] for u in diff]
    weak = [[[int(x ^ z == y)*(3+2*(x == h)) for z in range(2)] for x in range(2)]
            for y, h in product(range(2), repeat=2)]
    uniform = (1, 1)
    print("Length six. Last column is a finite lower bound on normalized discrepancy.")
    print("Channel              kappa      end moment    lower bound")
    for name, p, w in (("difference", uniform, diff), ("erasure", uniform, erase),
                       ("edge flip", uniform, noisy), ("skew prior", (1, 3), diff),
                       ("weak sign", uniform, weak)):
        k, end, lower = audit(p, w, 6)
        print(f"{name:16s}  {k:10.7f}   {end:10.7f}     {lower:10.7f}")
    print("Posterior, determinant, skew and finite discrepancy checks passed.")


if __name__ == "__main__":
    raw_tables()
    integer_channels()
    examples()
