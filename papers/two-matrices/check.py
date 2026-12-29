"""Exact checks for Which quadrics come from the determinant? Python 3.10+.

>>> complex_ranks(3, 1)
(0, 5, 5, 0)
>>> complex_ranks(5, 4)
(1, 24, 24, 1)
>>> node_coefficients()
(50, -50, 10, 616)
>>> reduction(8)
(1390, 1380, 10, 695)
>>> trivial_source(5)
(240, 120)
>>> ordered_model(3, 2)
(6, 65536)
"""

from fractions import Fraction as Q
from itertools import product, permutations
from math import factorial


def require(test):
    if not test:
        raise ArithmeticError("identity failed")


def plus(*terms):
    result = {}
    for a in terms:
        for i, x in a.items():
            result[i] = result.get(i, 0) + x
    return {i: x for i, x in result.items() if x}


def scale(c, a):
    return {i: c*x for i, x in a.items() if c*x}


def echelon(rows):
    pivots = {}
    for row in rows:
        v = row
        while v:
            j = min(v)
            if j not in pivots:
                pivots[j] = scale(Q(1, v[j]), v)
                break
            v = plus(v, scale(-v[j], pivots[j]))
    return pivots


def rank(rows):
    return len(echelon(rows))


def kernel(rows, n):
    pivots = echelon(rows)
    for i in range(n):
        if i not in pivots:
            v = {i: 1}
            for j in sorted(pivots, reverse=True):
                x = -sum(a*v.get(k, 0) for k, a in pivots[j].items())
                if x:
                    v[j] = x
            yield v


def mul(a, b):
    result = {}
    for (i, j), x in a.items():
        for (k, l), y in b.items():
            if j == k:
                result[i, l] = result.get((i, l), 0) + x*y
    return plus(result)


def trace(a, b):
    return sum(x*b.get((j, i), 0) for (i, j), x in a.items())


def complex_ranks(d, k):
    """Check all columns of the complex and every pair of basis vectors."""
    identity = {(i, i): 1 for i in range(d)}
    diag = {(i, i): 1 for i in range(k)}
    cofactor = {(i, i): 1 for i in range(d) if k-int(i < k) == d-1}
    # Independent row and column shears of a rank-k diagonal matrix.
    s, t = {(0, d-1): 2}, {(d-2, 0): 3}
    b = mul(plus(identity, s), mul(diag, plus(identity, t)))
    adj = mul(plus(identity, scale(-1, t)),
              mul(cofactor, plus(identity, scale(-1, s))))
    require(mul(b, adj) == mul(adj, b) == scale(int(k == d), identity))

    def remove_trace(x):
        return plus(x, scale(-Q(trace(x, identity), d), identity))

    def differential(i, x):
        if i == -2:
            return scale(x, adj)
        if i == -1:
            return remove_trace(mul(b, x)), remove_trace(mul(x, b))
        if i == 0:
            return plus(mul(x[0], b), scale(-1, mul(b, x[1])))
        return trace(adj, x)

    def pairing(i, x, y):
        if abs(i) == 2:
            return -x*y
        if abs(i) == 1:
            return -i*trace(x, y)
        return trace(x[0], y[0]) - trace(x[1], y[1])

    units = [{(i, j): 1} for i, j in product(range(d), repeat=2)]
    sl = [x for x in units if not trace(x, identity)]
    sl += [{(i, i): 1, (d-1, d-1): -1} for i in range(d-1)]
    middle = [(x, {}) for x in sl] + [({}, x) for x in sl]
    bases = {-2: [1], -1: units, 0: middle, 1: units, 2: [1]}

    def flatten(i, x):
        if i == 2:
            return {0: x} if x else {}
        if i == 0:
            return {(j, u): a for j, v in enumerate(x) for u, a in v.items()}
        return x

    images = {i: [differential(i, x) for x in bases[i]] for i in range(-2, 2)}
    for i, cols in images.items():
        for x, dx in zip(bases[i], cols):
            if i < 1:
                require(not flatten(i+2, differential(i+1, dx)))
            j = -i-1
            for y, dy in zip(bases[j], images[j]):
                require(pairing(i+1, dx, y) + (-1 if i % 2 else 1)*pairing(i, x, dy) == 0)
    ranks = tuple(rank(flatten(i+1, x) for x in cols) for i, cols in images.items())
    expected = (0, d*d-4, d*d-4, 0) if k == d-2 else (1, d*d-1, d*d-1, 1)
    require(ranks == expected)
    return ranks


def polynomial_product(*terms):
    # Monomials are sorted strings. Uppercase H, O, T stand for
    # the canonical class, a point on the first surface and the tensor.
    p = {"": 1}
    for a in terms:
        p = plus(*({"".join(sorted(u+v)): x*y} for u, x in p.items()
                   for v, y in a.items()))
    return p


def node_coefficients():
    # Character of E exp(nH) minus F in positive degrees through three.
    times = polynomial_product
    nh = {"Hn": 1}
    ch1 = times({"d": 1}, nh)
    ch2 = plus(scale(Q(1, 2), times(ch1, nh)), {"Tb": -1, "Oa": 1})
    ch3 = plus(scale(Q(1, 6), times(ch1, nh, nh)), times({"Tb": -1}, nh))
    # Newton identities for the virtual bundle.
    c1 = ch1
    c2 = plus(scale(Q(1, 2), times(c1, c1)), scale(-1, ch2))
    c3 = plus(scale(2, ch3), times(c1, c2), scale(-Q(1, 3), times(c1, c1, c1)))
    nodes = plus(times(c2, c2), scale(-1, times(c1, c3)))
    degree = {"HHHH": 6*10**2, "HHO": 10, "HHT": 0,
              "OO": 0, "OT": 0, "TT": 4*22*7}
    integral = {}
    for term, c in nodes.items():
        geom = "".join(j for j in term if j.isupper())
        integral = plus(integral, {term[len(geom):]: degree[geom]*c})
    keys = ("ddddnnnn", "ddnnnn", "adnn", "bb")
    require(integral == dict(zip(keys, (50, -50, 10, 616))))
    return tuple(int(integral[k]) for k in keys)


def reduction(r):
    """One reduction of rank r by three. Model the signed matrix traces."""
    require(r >= 8)
    # First block consists only of the scalars on the rank-r bundle.
    blocks = [(1, r, 0), (7, 1, -10), (4, 1, -21),
              (4, -1, -1), (7, -1, -12), (3, -1, -22)]
    gram, e, t = [], {}, {}
    for d, sign, twist in blocks:
        start = len(gram)
        for i, j in product(range(d), repeat=2):
            if i == j:
                e[len(gram)] = 1
                if twist:
                    t[len(gram)] = twist
            gram.append({start+j*d+i: sign})
    n = len(gram)

    def dual(v):
        return plus(*(scale(c, gram[i]) for i, c in v.items()))

    def dot(u, v):
        return sum(x*v.get(j, 0) for j, x in u.items())

    require(rank(gram) == n and dot(dual(e), e) == r-3)
    require(dot(dual(t), t) == dot(dual(e), t) == 0)
    traceless = list(kernel([dual(e)], n))
    forced = list(kernel([dual(e), dual(t)], n))
    require(rank(forced + [t]) == len(forced))
    restricted = [{i: a for i, v in enumerate(forced) if (a := dot(row, v))}
                  for row in map(dual, forced)]
    dimension = rank(restricted)
    radical = len(forced)-dimension
    require(radical == 1)
    # The first five copies of the forced space pair only with
    # the other five. In those five take the radical line.
    uniform = 5*(len(forced)+radical)
    require(uniform == 10*len(forced) - 5*dimension)
    result = 10*len(traceless), 10*len(forced), 10*radical, uniform
    require(result == (1390, 1380, 10, 695))
    return result


def trivial_source(d):
    units = [{(i, j): 1} for i, j in product(range(d), repeat=2) if i != j]
    sl = units + [{(i, i): 1, (d-1, d-1): -1} for i in range(d-1)]
    gram = [{i: a for i, v in enumerate(sl) if (a := trace(u, v))} for u in sl]
    require(rank(gram) == len(sl) == d*d-1)
    return 10*len(sl), 5*len(sl)


def ordered_model(s, e):
    """Orders in the quadratic example on the last page, after ramification."""
    labels = set(permutations(range(s)))
    require(len(labels) == factorial(s))
    q = 5*s
    orders = [e]
    for _ in range(q-1):
        orders.append(2*orders[-1])
    first_error = 2*orders[-1]
    require(first_error*len(labels) == e*2**q*factorial(s))
    return len(labels), first_error


def main():
    for d in (3, 5, 8):
        for k in (d-2, d-1, d):
            print("Matrix size", d, "rank", k, "complex ranks", complex_ranks(d, k))
    print("Node coefficients on d^4 n^4, d^2 n^4, ad n^2, b^2", node_coefficients())
    r = reduction(8)
    require(reduction(11) == reduction(17) == r)
    f = trivial_source(5)
    total = r[0]+f[0], r[3]+f[1]
    require(total == (1630, 815))
    print("Reduction, forced part, its radical, common isotropic dimension", r)
    print("Trivial source and its common isotropic dimension", f)
    print("Combined increase and common isotropic dimension", total)
    for s, e in ((2, 1), (3, 2), (5, 3)):
        print("Slots", s, "ramification", e, "labels and first error", ordered_model(s, e))


if __name__ == "__main__":
    main()
