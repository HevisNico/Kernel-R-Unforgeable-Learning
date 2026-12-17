"""Finite checks for inference.tex, with no external packages."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, exp, log, sqrt


def words(n):
    return product((0, 1), repeat=n)


def path_check():
    # A nonuniform one-dependent ideal law. Work with reset flags explicitly.
    # Enumerate both product masses and the common success mass in Lemma 2.
    n, v, p = 7, 3, F(7, 15)
    rates = [F(i, 9) for i in (2, 5, 6, 4, 3, 5)]
    ideal = {}
    for u in words(n-1):
        field = (0,) + u + (0,)
        z = tuple(a ^ b for a, b in zip(field, field[1:]))
        w = F(1)
        for value, rate in zip(u, rates):
            w *= rate if value else 1-rate
        ideal[z] = w
    assert sum(ideal.values()) == 1

    @lru_cache(None)
    def event(mask, y):
        return sum(mass for z, mass in ideal.items()
                   if all(z[i] == y[i] for i in mask))

    def weight(req, y):
        # Aggregate flag configurations by which of the adjacent strips reset.
        out = [F(0)]*4
        for flags in words(n):
            key = flags[1]*flags[2] + 2*flags[4]*flags[5]
            keep = tuple(i for i in req if not flags[i])
            h = sum(flags)
            out[key] += ((2*p)**h * (1-2*p)**(n-h) * event(keep, y)
                         / 2**(len(req)-len(keep)))
        return out

    # Using actual dependence length L=1 and two strips on each side also
    # gives a nonvacuous bound with s=2. Check both choices of strip width.
    trials = 0
    for y in words(n):
        for req in [(0, 1, 2, 4, 5, 6), (0, 2, 4, 6)]:
            near = tuple(i for i in req if 1 <= i <= 5)
            a, b, c, d = (weight(t, y) for t in (req+(v,), near, req, near+(v,)))
            u, w = sum(a)*sum(b), sum(c)*sum(d)
            assert a[3]*b[3] == c[3]*d[3]
            for length, strips in [(1, 2), (2, 1)]:
                delta = 2*(1-(p/(1-p))**(2*length))**strips
                assert 0 < delta < 1
                assert (1-delta)*u <= w and (1-delta)*w <= u
                if length == 2:
                    assert a[3]*b[3] >= (1-delta)*max(u, w)
            trials += 1
    print(f"Path, {trials} exact likelihood exchanges with complete and sparse histories")


def subsets(s):
    b = s
    while True:
        yield b
        if not b:
            break
        b = (b-1) & s


def expansion_check():
    # Each edge carries an independent bit of bias 1/3. Each site takes
    # the parity of its incident bits before the final independent flips.
    n, ell = 6, 4
    edges = [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (3, 5)]
    graph = [0]*n
    for i, j in edges:
        graph[i] |= 1 << j
        graph[j] |= 1 << i
    d = 1+max(x.bit_count() for x in graph)
    rho = F(1, 32*d)
    full = (1 << n)-1
    moment = []
    for s in range(1 << n):
        m = rho**s.bit_count()
        for i, j in edges:
            if ((s >> i) ^ (s >> j)) & 1:
                m *= F(1, 3)
        moment.append(m)

    def connected(s):
        seen = s & -s
        while seen:
            old = seen
            for i, mask in enumerate(graph):
                if (seen >> i) & 1:
                    seen |= mask & s
            if old == seen:
                return seen == s
        return False

    count = 0
    for y in [0, 13, 35, full]:
        logs, exact, parts = {}, {}, {}
        for a in range(full+1):
            f = [F(0)]*(n+1)
            for s in subsets(a):
                f[s.bit_count()] += (-1)**((s & y).bit_count()) * moment[s]
            exact[a] = sum(f)
            assert exact[a] > 0
            # Formal derivative identity f (log f)' = f'.
            g = [F(0)]
            for j in range(1, ell+1):
                g.append(f[j]-sum((i*g[i]*f[j-i] for i in range(1, j)), F(0))/j)
            logs[a] = g
            parts[a] = [sum((-1)**((a ^ b).bit_count())*logs[b][j]
                            for b in subsets(a)) for j in range(ell+1)]
            for j, value in enumerate(parts[a]):
                if not connected(a) or a.bit_count() > j:
                    assert not value
        for a in range(1, full+1):
            for v in range(n):
                bit = 1 << v
                if not a & bit:
                    continue
                for j in range(1, ell+1):
                    local = sum(parts[s][j] for s in subsets(a)
                                if s & bit and s.bit_count() <= ell and connected(s))
                    assert local == logs[a][j]-logs[a ^ bit][j]
                ratio = exact[a]/exact[a ^ bit]
                assert abs(ratio-1) <= F(1, 2*d)
                assert abs(log(ratio)-float(sum(logs[a])-sum(logs[a ^ bit]))) <= log(2)/2**ell
                count += 1
    print(f"Graph, {count} conditional log expansions checked coefficient by coefficient")


def parity_check():
    count = 0
    for p, m, blocks in product((.07, .23, .42), range(2, 9), range(1, 8)):
        a = (1-2*p)**m
        # The number of even blocks is a sufficient statistic.
        tv = 0
        for j in range(blocks+1):
            tv += comb(blocks, j)*abs((1+a)**j*(1-a)**(blocks-j)-1)/2**(blocks+1)
        assert tv + 1e-12 >= 1-exp(-blocks*a*a/8)
        count += 1
    print(f"Parity, {count} total variation lower bounds checked")


def direction_check():
    # Two m-bit groups with even-word noise after iid flips of rate 1/4.
    m = 2
    size = 1 << m
    # 16 q(z) is 5 for even words, 3 for odd words.
    weights = [5, 3, 3, 5]
    states = list(product(range(size), repeat=2))
    total = 0
    for t in (1, 2, 3):
        mass = loss = risk_p = risk_m = 0
        paths = set()
        for movie in product(states, repeat=t+1):
            p, rev = 1, 1
            residuals = []
            for (a, b), (aa, bb) in zip(movie, movie[1:]):
                p *= weights[a ^ bb]
                rev *= weights[aa ^ b]
                residuals.extend((a ^ bb, aa ^ b))
            paths.add((movie[0], tuple(residuals)))
            mass += p
            loss += min(p, rev)
            risk_p += rev if p >= rev else p
            risk_m += p if p >= rev else rev
            total += 1
        den = size**2*(16*size)**t
        assert mass == den and len(paths) == len(states)**(t+1)
        assert risk_p + risk_m == 2*den
        independent = 0
        for z in product(range(size), repeat=2*t):
            p, rev = 1, 1
            for j in range(t):
                p *= weights[z[2*j]]
                rev *= weights[z[2*j+1]]
            independent += min(p, rev)
        assert independent*size**2 == loss
        c = sum(sqrt(w/(16*size)) for w in weights)
        assert loss/(2*den) <= c**(2*t)/2 + 1e-12
        lower = 3*c**(2*t)*exp(-m*sqrt(t)*log(4))/8
        assert lower <= loss/(2*den)
    print(f"Time reversal, {total} movies, exact bijections, risk sums and independent tests passed")


if __name__ == "__main__":
    path_check()
    expansion_check()
    parity_check()
    direction_check()
