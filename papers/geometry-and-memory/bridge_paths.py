"""Three-frame extraction of path statistics under heterogeneous retention.

The simulator sums over all three-state histories at every site and uses
conditional probabilities for fresh reports. The reader receives only queries
on the tracks of a path. Each track may have its own time reversal. Letter
inner products and marginal-weighted coincidences are invariant under any
fixed per-track renaming. All computations use rational arithmetic.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt, lcm, prod


def scaled(values):
    denominator = lcm(*(x.denominator for x in values))
    return tuple(int(x*denominator) for x in values), denominator


def simulator(pi, channel, rates, flips):
    sites = range(len(pi))
    histories = list(product(sites, repeat=3))
    table = {(x, z): channel(x, z) for x in sites for z in sites}
    letters = range(len(table[0, 0]))
    mu = [sum(pi[z]*table[0, z][y] for z in sites) for y in letters]
    assert sum(pi) == 1 and min(pi) > 0 and min(mu) > 0
    for x, z in table:
        assert table[x, z] == table[z, x]
        assert min(table[x, z]) >= 0 and sum(table[x, z]) == 1
        for y in letters:
            assert sum(pi[j]*table[x, j][y] for j in sites) == mu[y]

    def mass(h, r):
        x, y, z = h
        return pi[x]*(r*(x == y)+(1-r)*pi[y])*(r*(y == z)+(1-r)*pi[z])

    laws = [scaled([mass(h, r) for h in histories]) for r in rates]
    blocks = {}
    for weighted, interval in product((False, True), (0, 1, 2)):
        i, j = ((0, 1), (1, 2), (0, 2))[interval]
        raw = []
        for v in histories:
            for u in histories:
                f, g = table[u[i], v[i]], table[u[j], v[j]]
                if weighted:
                    raw.append(sum(a*b/p for a, b, p in zip(f, g, mu))-1)
                else:
                    raw.append(sum((a-p)*(b-p) for a, b, p in zip(f, g, mu)))
        vec, scale = scaled(raw)
        size = len(histories)
        blocks[weighted, interval] = ([vec[k:k+size] for k in range(0, len(vec), size)],
                                      scale)

    @lru_cache(None)
    def propagate(start, intervals, weighted):
        weights, norm = laws[start+len(intervals)]
        if not intervals:
            return weights, norm
        row, den = propagate(start, intervals[:-1], weighted)
        j = intervals[-1]
        if j != 2:
            j ^= flips[start+len(intervals)-1]
        columns, scale = blocks[weighted, j]
        return tuple(v*sum(a*b for a, b in zip(row, col))
                     for v, col in zip(weights, columns)), den*norm*scale

    def query(start, intervals, weighted=False):
        row, den = propagate(start, tuple(intervals), weighted)
        return F(sum(row), den)

    return query


def calibrate(m, n, a):
    """Solve m=(1-p)/x+p/x^2, n=(1-p)/y+p/y^2, xy=a.

    Each candidate rate increases strictly in p. A mediant search is exact
    here because the simulated rates are rational. No rate grid is supplied.
    """
    def ratio(u, v):
        return v*(u*v-1)/(1-v)

    low, high = F(0), F(1)
    for _ in range(1000):
        x = F(low.numerator+high.numerator, low.denominator+high.denominator)
        if x <= a or m*x <= 1:
            low = x
            continue
        y = a/x
        if n*y <= 1:
            high = x
            continue
        p = ratio(m, x)
        diff = p-ratio(n, y)
        if diff == 0:
            assert 0 < p <= 1
            return p
        if diff < 0:
            low = x
        else:
            high = x
    raise AssertionError("Mediant test budget exceeded")


def decode(size, query):
    edge = [query(i, (2,))/query(i, (0,)) for i in range(size)]
    alignment, ratios, contacts = [0], [], set()
    for i in range(size-1):
        skew = [query(i, (0, j))/(edge[i]*edge[i+1]) for j in (0, 1)]
        assert max(skew) > min(skew) > 0
        alignment.append(alignment[-1] ^ int(skew[1] > skew[0]))
        contacts.add(min(skew))
        ratios.append(max(skew)/min(skew))
    assert len(contacts) == 1
    p = calibrate(ratios[0], ratios[1], edge[1])
    inner = []
    for m in ratios:
        d = (1-p)**2+4*m*p
        root = F(isqrt(d.numerator), isqrt(d.denominator))
        assert root**2 == d
        inner.append((1-p+root)/(2*m))
    rates = [edge[0]/inner[0]] + inner + [edge[-1]/inner[-1]]
    assert all(rates[i]*rates[i+1] == edge[i] for i in range(size))

    def statistic(length):
        value = F(0)
        for gaps in product((0, 1), repeat=length-1):
            intervals = [0]
            weight = F(1)
            for x, g in zip(inner, gaps):
                intervals.append(intervals[-1] ^ (1-g))
                weight *= (x*x if g else -x)/(1-x)
            local = tuple(j ^ flip for j, flip in zip(intervals, alignment))
            value += weight*query(0, local, True)
        return 1+value/prod(edge[:length])

    return rates, alignment, p, [statistic(j) for j in range(1, size+1)]


def spatial(pi, channel, size):
    """Independent check via B_j = sum_y mu_y P_y^* B_{j-1} P_y."""
    q = len(pi)
    states = range(q)
    mu = [sum(pi[z]*channel(0, z)[y] for z in states)
          for y in range(len(channel(0, 0)))]

    def mm(a, b):
        return [[sum(a[i][k]*b[k][j] for k in states) for j in states] for i in states]

    letters = [[[pi[j]*channel(i, j)[y]/p for j in states] for i in states]
               for y, p in enumerate(mu)]
    b = [[F(i == j) for j in states] for i in states]
    values = []
    for _ in range(size):
        # Symmetry makes all P_y self-adjoint in L^2(pi).
        terms = [mm(a, mm(b, a)) for a in letters]
        b = [[sum(p*t[i][j] for p, t in zip(mu, terms)) for j in states] for i in states]
        values.append(sum(b[i][i] for i in states))
    return values


def cases():
    skew = (F(1, 2), F(1, 3), F(1, 6))
    yield "unequal hidden split", skew, lambda x, z: (
        F((x == 0) == (z == 0)), F((x == 0) != (z == 0)))
    flat = (F(1, 4),)*4

    def mixed(x, z):
        h, k = divmod(x ^ z, 2)
        return tuple(F(y//3 == h and y % 3 in (k, 2), 2) for y in range(6))
    yield "partly erased", flat, mixed
    yield "four exact classes", flat, lambda x, z: tuple(F(i == x ^ z) for i in range(4))

    def soft(x, z):
        row = (1, -2, 1)
        col = (0, 1, -2)
        sign = F(row[x]*row[z]+col[x]*col[z], 12)
        return (1+sign)/2, (1-sign)/2
    # The first row is centred against (1/2,1/3,1/6), as is the second.
    yield "skew stochastic", skew, soft


if __name__ == "__main__":
    assert __debug__, "Enable assertions."
    grid = (F(1, 2), F(2, 5), F(2, 3), F(4, 7), F(3, 5), F(1, 4), F(3, 4), F(5, 6))
    count = patterns = 0
    for name, pi, channel in cases():
        size = len(grid)-1
        wanted = spatial(pi, channel, size)
        for j, rates in enumerate((grid, grid[::-1], (F(3, 5),)*len(grid))):
            flips = [(i*i+i//2+j) % 2 for i in range(size)]
            query = simulator(pi, channel, rates, flips)
            recovered, order, p, values = decode(size, query)
            assert tuple(recovered) == rates
            assert order == [f ^ flips[0] for f in flips]
            assert values == wanted
            count += size
            patterns += 2**size-1
        print(f"{name:<21} p={p}  first={wanted[0]}  seventh={wanted[-1]}")
    print(f"{count} exact path values from {patterns} interval patterns in three frames.")
    print("All site rates, relative reversals and spatial trace predictions agree.")
