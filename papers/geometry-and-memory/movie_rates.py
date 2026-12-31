"""Four-frame incidence with site-specific rates. Exact rational arithmetic."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt, prod

COLUMNS = (0, 1, 2)
PAIRS = tuple(combinations(COLUMNS, 2))


def root(u):
    # The test grid uses square rational rates, hence all roots are rational.
    t = F(isqrt(u.numerator), isqrt(u.denominator))
    assert t*t == u
    return t


def smallest_base(q, r, s, u):
    """Recover one or two active bases from the first four power moments."""
    det = q*s-r*r
    assert q > 0 and det >= 0
    if not det:
        assert q*u == r*s
        return r/q
    total = (q*u-r*s)/det
    pair = (r*u-s*s)/det
    return (total-root(total**2-4*pair))/2


def classify(lags):
    """Observe only lag moments. Pair entries begin at virtual lag zero."""
    a = [lags[i,][1]/lags[i,][0] for i in COLUMNS]
    for i, j in PAIRS:
        _, q, r, _ = lags[i, j]
        if q and r == a[i]*a[j]*q:
            return "disjoint pair"
    first, second = lags[COLUMNS]
    if first == 0:
        return "zero star" if sum(lags[p][1] > 0 for p in PAIRS) == 1 else "triangle"
    scale = max(a[i]*a[j]/smallest_base(*lags[i, j]) for i, j in PAIRS)
    is_star = second*scale**3 < first*prod(a)
    reason = fit_triangle(lags, a, first, second)
    assert is_star == reason.endswith("star")
    return reason


def fit_triangle(lags, a, first, second):
    """Cross-check by fitting a candidate triangle one pair at a time."""
    minimum = F(1)
    for i, j in PAIRS:
        t = root(a[i]*a[j]/a[3-i-j])
        if t >= 1:
            return "invalid rate star"
        lo, hi = a[i]*a[j]/t, a[i]*a[j]/(t*t)
        q, r, s, u = lags[i, j]
        assert q > 0
        # Does a nonnegative mixture of these two bases reproduce all four lags?
        if not (lo*q <= r <= hi*q and s == (lo+hi)*r-lo*hi*q
                and u == (lo+hi)*s-lo*hi*r):
            return "pair mismatch star"
        if r < hi*q:
            minimum *= t
    return "triple mismatch star" if second < minimum*first else "triangle"


def conditional_means(edges, states, sign):
    """Enumerate hidden states. Each fresh binary report has mean sign(x,z)."""
    vertices = sorted({v for e in edges for v in e})
    table = []
    for bits in product((False, True), repeat=len(vertices)):
        keep = [v for v, b in zip(vertices, bits) if b]
        draw = [v for v, b in zip(vertices, bits) if not b]
        # At lag l each site keeps its state with probability rho_v**l.
        # Given the retained states all other coordinates are independent redraws.
        sums = defaultdict(int)
        for word in product(states, repeat=len(vertices)):
            x = dict(zip(vertices, word))
            sums[tuple(x[v] for v in keep)] += prod(sign(x[i], x[j]) for i, j in edges)
        # Centred one-hot inner product for fair signs Y, Y' is YY'/2.
        value = F(sum(y*y for y in sums.values()),
                  2**len(edges)*len(states)**(len(keep)+2*len(draw)))
        if value:
            table.append((keep, draw, value))
    return table


def moments(table, rho, lags):
    # Virtual lag zero retains all states with fresh independent emissions.
    return tuple(sum((value*prod(rho[v]**l for v in keep)*
                      prod(1-rho[v]**l for v in draw)
                      for keep, draw, value in table), F(0)) for l in lags)


def channels():
    yield "same bit", range(2), lambda a, b: (-1)**(a+b)
    yield "different bits", range(4), lambda a, b: (-1)**(a//2+b%2)
    yield "partial activity", range(3), lambda a, b: (a-1)*(b-1)
    yield "disjoint activity", range(4), lambda a, b: (1,-1,0,0)[a]*(0,0,1,-1)[b]
    yield "cyclic", range(3), lambda a, b: (0, 1, -1)[(a-b) % 3]


if __name__ == "__main__":
    rates = (F(1, 4), F(4, 5)**2, F(4, 5)**4)
    shapes = {"triangle": ((0, 1), (1, 2), (2, 0)),
              "star": ((0, 1), (0, 2), (0, 3)),
              "disjoint pair": ((0, 1), (1, 2), (2, 3))}
    counts = Counter()
    collision = 0
    for name, states, sign in channels():
        assert all(sum(sign(a, b) for a in states) == sum(sign(b, a) for a in states) == 0
                   for b in states)
        for shape, base in shapes.items():
            n = len({v for e in base for v in e})
            for directions in product((1, -1), repeat=3):
                edges = [e[::d] for e, d in zip(base, directions)]
                tables = {p: conditional_means([edges[i] for i in p], states, sign)
                          for size in (1, 2, 3) for p in combinations(COLUMNS, size)}
                for rho in product(rates, repeat=n):
                    data = {p: moments(tab, rho, range(4) if len(p) == 2 else (1, 2))
                            for p, tab in tables.items()}
                    result = classify(data)
                    assert ("star" if result.endswith("star") else result) == shape
                    counts[result] += 1
                    if result == "triple mismatch star":
                        if any(rho[i+1]*rho[j+1] == rho[4-i-j] for i, j in PAIRS):
                            collision += 1
    assert collision > 0
    for reason in sorted(counts):
        print(f"{reason:<23} {counts[reason]:5d}")
    print("Stars passing pair tests with a squared-rate collision:", collision)
    print("All", sum(counts.values()), "cases correctly classified. Both tests agree.")
