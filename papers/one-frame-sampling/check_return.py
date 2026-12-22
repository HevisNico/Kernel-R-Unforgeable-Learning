#!/usr/bin/env python3
"""Finite checks for Can a fading trace call itself back? Python 3.10+."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import exp, isclose, log, sqrt
from random import Random


def check(ok, where):
    if not ok:
        raise ArithmeticError(where)


def close(x, y):
    check(isclose(x, y, rel_tol=1e-10, abs_tol=1e-10), (x, y))


def transpose(a):
    return [list(row) for row in zip(*a)]


def multiply(a, b):
    cols = transpose(b)
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def scale(a, k):
    return [[k*x for x in row] for row in a]


def plus(a, b):
    return [[x+y for x, y in zip(u, v)] for u, v in zip(a, b)]


def diagonal(xs):
    return [[x if i == j else F(0) for j in range(len(xs))] for i, x in enumerate(xs)]


def inverse(a):
    # The matrices inverted here have positive definite symmetric part.
    n = len(a)
    rows = [u[:] + v for u, v in zip(a, diagonal([F(1)] * n))]
    for i in range(n):
        pv = rows[i][i]
        check(pv > 0, "pivot")
        rows[i] = [x/pv for x in rows[i]]
        for j in range(n):
            if i != j:
                rows[j] = [x-rows[j][i]*y for x, y in zip(rows[j], rows[i])]
    return [row[n:] for row in rows]


def total(a):
    return sum(map(sum, a))


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def passive():
    # In free motion starting at (-1,2), the first coordinate crosses
    # zero at t0. The figure uses a normalized new initial state (0,1).
    t0 = log(3)/2
    close(exp(-t0)-3*exp(-3*t0), 0)
    close((exp(-t0)-exp(-3*t0))/2, 1/(3*sqrt(3)))
    count = 0
    for d, w in product(range(1, 21), (F(1, 20), F(1, 10), F(1, 5))):
        b = F(4, 5)
        # Diagonal similarity by (1,sqrt(2),...,sqrt(2),1) removes the
        # radicals. Endpoint observations are unchanged by this scaling.
        p = diagonal([b-2*w]*(d+1))
        for i in range(d):
            p[i][i+1] = (2 if i == 0 else 1)*w
            p[i+1][i] = (2 if i+1 == d else 1)*w
        z = [[F(int(i == d))] for i in range(d+1)]
        for _ in range(d):
            check(z[0][0] == 0, "earlier signal")
            z = multiply(p, z)
        check(z[0][0] == 2*w**d, "sharp signal")
        count += 1
    print(f"Passive response: peak verified, {count} exact path tests (gaps 1..20)")


class Gap:
    """States 0..k-1 are quiet. Later indices have the supplied labels."""

    def __init__(self, flow, masses, labels):
        self.flow, self.pi, self.labels = flow, masses, labels
        self.n = n = len(flow)
        self.k = k = n-len(labels)
        self.m = max(labels)+1
        check(sum(masses) == 1 and min(masses) > 0, "masses")
        check([sum(u) for u in flow] == [sum(u) for u in transpose(flow)], "balance")
        check(all(min(row) >= 0 and row[i] == 0 for i, row in enumerate(flow)), "flows")
        self.F = self.boundary(transpose(flow))
        self.G = self.boundary(flow)
        self.r = total(self.F)
        check(self.r == total(self.G) > 0, "entrances")
        self.K = [[sum(flow[x]) if x == y else -flow[x][y] for y in range(k)]
                  for x in range(k)]
        self.D = diagonal(masses[:k])

    def boundary(self, flow):
        return [[sum(flow[x][self.k+i] for i, a in enumerate(self.labels) if a == j)
                 for j in range(self.m)] for x in range(self.k)]

    def transform(self, s):
        inv = inverse(plus(self.K, scale(self.D, s)))
        return scale(multiply(transpose(self.F), multiply(inv, self.G)), 1/self.r)

    def initial(self):
        # Boundary law and its derivative from the transient rate matrix.
        left = scale(transpose(self.F), 1/self.r)
        right = multiply(inverse(self.D), self.G)
        gen = scale(multiply(inverse(self.D), self.K), -1)
        return multiply(left, right), multiply(left, multiply(gen, right))

    def add(self, x, y, c):
        flow = [row[:] for row in self.flow]
        flow[x][y] += c
        flow[y][x] += c
        return Gap(flow, self.pi, self.labels)

    def average(self):
        return Gap(scale(plus(self.flow, transpose(self.flow)), F(1, 2)), self.pi, self.labels)

    def cost(self):
        # Float check of (11) and integrated (16), using unscaled flows:
        # D^(1/2) N D^(1/2) has diagonal sum_j f_ij.
        f = self.flow
        n, k = self.n, self.k
        g = [[sqrt(f[i][j]*f[j][i]) for j in range(n)] for i in range(n)]
        u = self.boundary(g)
        h = [[float(sum(f[i])) if i == j else -g[i][j] for j in range(k)]
             for i in range(k)]
        rho = total(multiply(transpose(u), multiply(inverse(h), u))) / float(self.r)
        sigma = 0.
        for i, j in combinations(range(n), 2):
            if i < k and f[i][j] != f[j][i]:
                sigma += float(f[i][j]-f[j][i])*log(f[i][j]/f[j][i])
        return rho, sigma/float(self.r)


def example(alpha=None, rate=F(0)):
    # Pass a nonzero alpha for (8), otherwise build the phase example.
    signs = (-1, 1)
    f = [[F(0)]*6 for _ in range(6)]
    pi = [F(1, 8)]*4 + [F(1, 4)]*2 if alpha else [F(1, 6)]*6
    for x, (u, v) in enumerate(product(signs, repeat=2)):
        i = x % 2
        for k, a in enumerate(signs, 4):
            if alpha:
                enter = (1+a*alpha*(u+v))/4
                leave = (1+a*alpha*(u-v))/2
            else:
                d, e = (F(4, 5), F(1, 5)) if i == 0 else (F(1, 5), F(4, 5))
                enter = d*(1+a*u*(F(3, 4) if i == 0 else 0))/2
                leave = e*(1+a*u*(F(-3, 4) if i == 0 else F(1, 4)))/2
            f[k][x], f[x][k] = pi[k]*enter, pi[x]*leave
        flip = rate/2 if alpha else rate + (F(3, 5) if i == 0 else 0)
        f[x][x ^ 1] = pi[x]*flip
    return Gap(f, pi, [0, 1])


def examples():
    ss = [F(0), F(1, 7), F(1), F(5)]
    alpha = F(2, 5)
    rates = [F(0), F(1, 10), F(1), F(16)]
    base = example()
    for c in rates:
        four, phase = example(alpha, c), example(rate=c)
        j0, slope = phase.initial()
        check(total(j0) == F('.32'), "initial density")
        check(total(slope) == F('.128') + F('.36')*c, "density slope")
        check(trace(slope)-trace(base.initial()[1]) == F('.285')*c, "match slope")
        for s in ss:
            j = four.transform(s)
            check(total(j) == 1/(1+s), "constant exit rate")
            check(2*trace(j)-total(j) == alpha**2*(1/(1+s)-1/(1+s+c)), "flip")
            det = s*s+(F('1.6')+2*c)*s+F('.64')+c
            jp = phase.transform(s)
            check(total(jp) == (F('.32')*s+F('.64')+c)/det, "two phases")
            check(2*trace(jp)-total(jp) == (F('.03')*c-F('.09')*s)/det, "phase signs")
            base_det = (s+F('.8'))**2
            check(total(jp)-total(base.transform(s)) == F('.36')*c*s*s/(base_det*det),
                  "integrated distribution comparison")

    match = trace(example(alpha, F(16)).transform(F(0)))
    check(match == F(489, 850), "agreement")
    h = log(8/7)
    area = alpha**2*((1-F(7, 8)**17)**2/17 - F(1, 8)**2)
    close(area, float(alpha)**2*((1-exp(-17*h))**2/17 - (1-exp(-h))**2))
    check(area > 0, "time bins")
    rho, sigma = example(alpha, F(16)).cost()
    check(area <= 1-rho <= sigma/4, "bin bound")
    print(f"Two chains: {len(rates)*len(ss)*2} exact discounted tables checked")
    print(f"Match at alpha=2/5, lambda=16: {match} = {float(match):.9f}")
    print(f"Signed bin difference: {float(area):.9f}, lower bound: {4*float(area):.9f} nats")


def chains():
    # Complete positive supports, with circulation on random directed
    # cycles. Repeated active labels test aggregation. Use the same
    # deterministic stream on Python versions with different randrange.
    rng = Random(260921)

    def pick(k):
        return int(rng.random()*k)

    for k, labels, reversible in product((2, 3, 4), ([0, 1], [0, 1, 0, 2]), (True, False)):
        n = k+len(labels)
        for _ in range(6):
            f = [[F(0)]*n for _ in range(n)]
            for i, j in combinations(range(n), 2):
                f[i][j] = f[j][i] = F(1+pick(4), 20)
            if not reversible:
                for _ in range(4):
                    cycle = sorted(range(n), key=lambda i: rng.random())[:3+pick(n-2)]
                    amount = F(2+pick(24), 20)
                    for i, j in zip(cycle, cycle[1:]+cycle[:1]):
                        f[i][j] += amount
            weights = [F(1+pick(12)) for _ in range(n)]
            yield Gap(f, [w/sum(weights) for w in weights], labels), reversible


def check_entrance(chain):
    j = chain.transform(F(0))
    check(total(j) == 1, "normalization")
    p = [sum(col)/chain.r for col in transpose(chain.F)]
    q = [sum(col)/chain.r for col in transpose(chain.G)]
    check(list(map(sum, j)) == p and list(map(sum, transpose(j))) == q, "marginals")
    if chain.F == chain.G and chain.K == transpose(chain.K):
        u = [[x-sum(row)*v for x, v in zip(row, p)] for row in chain.F]
        cov = multiply(transpose(u), multiply(inverse(chain.K), u))
        check(j == plus(multiply(transpose([p]), [p]), scale(cov, 1/chain.r)), "shuffle")
        check((trace(cov) > 0) == any(any(row) for row in u), "strict advantage")


def perturbations():
    signs = Counter()
    count = multi = n_chains = 0
    for chain, reversible in chains():
        n_chains += 1
        check_entrance(chain)
        bar = chain.average()
        check_entrance(bar)
        rho, sigma = chain.cost()
        if reversible:
            close(sigma, 0)
            close(rho, 1)
        check(-1e-10 <= 1-rho <= sigma/4+1e-10, "path affinity")
        edges = list(combinations(range(chain.k), 2))
        all_edges = chain
        for x, y in edges:
            all_edges = all_edges.add(x, y, F(3, 7))
        for s in (F(0), F(2, 3), F(4)):
            j, jb = chain.transform(s), bar.transform(s)
            gap = trace(jb)-trace(j)
            check(0 <= gap and float(gap) <= 1-rho+1e-10, "reversible comparison")
            check(trace(all_edges.transform(s)) <= trace(jb), "several edges")
            multi += 1
            inv = inverse(plus(chain.K, scale(chain.D, s)))
            past = multiply(transpose(inv), chain.F)
            future = multiply(inv, chain.G)
            for x, y in edges:
                a = [i-k for i, k in zip(past[x], past[y])]
                b = [i-k for i, k in zip(future[x], future[y])]
                dot = sum(i*k for i, k in zip(a, b))
                resistance = inv[x][x]+inv[y][y]-inv[x][y]-inv[y][x]
                check(resistance > 0, "denominator")
                for c in (F(1, 13), F(7)):
                    new = chain.add(x, y, c).transform(s)
                    diff = scale(multiply(transpose([a]), [b]), -c/(chain.r*(1+c*resistance)))
                    check(plus(j, diff) == new, "finite response")
                    gain = trace(new)-trace(j)
                    check((gain > 0) == (dot < 0) and (gain == 0) == (dot == 0), "sign")
                    check(gain <= gap and (not reversible or gain <= 0), "gain bound")
                    if s == 0:
                        signs["up" if gain > 0 else "down" if gain < 0 else "flat"] += 1
                    count += 1
    check(signs["up"] > 0 and signs["down"] > 0, "both directions")
    print(f"Generated chains: {n_chains}, exact single-edge updates: {count}")
    print(f"Undiscounted changes: {signs['up']} up, {signs['down']} down, {signs['flat']} flat")
    print(f"Simultaneous changes and entropy bounds: {multi} checks")
    print("All checks passed.")


if __name__ == "__main__":
    passive()
    examples()
    perturbations()
