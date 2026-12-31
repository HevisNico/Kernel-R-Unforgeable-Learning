"""Exact checks for the fourth coefficient at the Fermat cubic.

>>> incidence()
(6, (-12, 63, 63, -12), 108)
>>> path()
(1, -2, -1, 1, 2, -1, 0)
>>> pole()
(Fraction(1, 108), Fraction(-1, 162), Fraction(-1, 54))
>>> cycle()
(2, 6, 4)
>>> supports()
(51, 15)
>>> sectors(1)
((4, 1), (1, 4))
>>> sectors(3)
((6, 0), (4, 1), (1, 4), (0, 6))
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def require(condition):
    if not condition:
        raise ArithmeticError("identity failed")


def pole():
    """Reduce z first, then two powers of Fermat partials in x."""
    def coefficient(k):
        # The expansion starts at pole three. After reducing z, the
        # two negative signs from the partials in x cancel.
        start = (-1)**k*comb(k+2, 2)
        first = start*Q(k-2, 3*(k+2))
        return first*Q(1, 3*(k+1))*Q(1, 3*k)

    require(coefficient(2) == 0)
    fourth, third = coefficient(4), coefficient(3)
    correction = -third*(-3)
    require(fourth == Q(1, 108) and third == -Q(1, 162))
    require(correction == -2*fourth)
    return fourth, third, correction


def reduce_twice(word):
    """Apply T, recording the remaining monomial and its integer factor."""
    powers = Counter(word)
    if sum(k//3 for k in powers.values()) != 2:
        return "", 0
    weight = 1
    rest = ""
    for variable, k in powers.items():
        while k >= 3:
            weight *= k-2
            k -= 3
        if k == 2:
            return "", 0
        rest += variable*k
    return rest, weight


def cycle():
    """Take [xyv] at x minus [ryv] at the unused variable r."""
    edges = dict(a="xu", b="xv", c="yu", e="yv")

    def coefficient(k):
        # In the cubic term the remaining factor d is outside T.
        # Enumerating ordered factors supplies all multinomial coefficients.
        result = Counter()
        for labels in product(edges, repeat=4):
            inside = "".join(edges[j] for j in labels[:k])
            outside = "".join(edges[j] for j in labels[k:])
            key = "".join(sorted(labels))
            for variable, sign in (("x", 1), ("r", -1)):
                rest, weight = reduce_twice(variable+inside)
                if sorted(rest+outside) == sorted(variable+"yv"):
                    result[key] += sign*weight
        return {key: value for key, value in result.items() if value}

    fourth, third = coefficient(4), coefficient(3)
    require(fourth == {"aaae": 4, "aabc": 12, "bbbe": 8})
    require(third == {"aaae": 1, "aabc": 3, "bbbe": 4})
    top, _, correction = pole()
    total = Counter(fourth)
    for key, value in third.items():
        total[key] += value*correction/top
    require({k: v for k, v in total.items() if v} == {"aaae": 2, "aabc": 6})
    # The two perfect matchings contribute ae and bc.
    matching = ["".join(pair) for pair in combinations(edges, 2)
                if len(set(edges[pair[0]]+edges[pair[1]])) == 4]
    require(matching == ["ae", "bc"])
    # Substitute ae = -bc in 2*a^3*e + 6*a^2*b*c.
    remaining = total["aabc"]-total["aaae"]
    require(remaining == 4)
    return int(total["aaae"]), int(total["aabc"]), int(remaining)


def supports():
    """Enumerate graphs passing the degree and matching conditions."""
    edges = list(combinations(range(5), 2))
    small = cycles = 0
    for flags in product(range(2), repeat=len(edges)):
        graph = [edge for edge, flag in zip(edges, flags) if flag]
        degree = Counter(i for edge in graph for i in edge)
        if any(value > 2 for value in degree.values()):
            continue
        matchings = Counter(tuple(sorted(a+b)) for a, b in combinations(graph, 2)
                            if len(set(a+b)) == 4)
        if 1 in matchings.values():
            continue
        if len(degree) <= 3:
            small += 1
        else:
            require(len(degree) == 4 and set(degree.values()) == {2})
            require(list(matchings.values()) == [2])
            cycles += 1
    require((small, cycles) == (51, 15))
    return small, cycles


def sectors(exterior):
    """Adjoin one or three cubes to the four variables of the cubic surface."""
    require(exterior in (1, 3))
    low, high = (1, 4) if exterior == 1 else (2, 5)
    counts = Counter()
    for word in product(range(2), repeat=4+exterior):
        counts[sum(word), word[4:]] += 1
    pairs = []
    for k in range(exterior+1):
        choices = {(counts[low, tail], counts[high, tail])
                   for tail in product(range(2), repeat=exterior) if sum(tail) == k}
        require(len(choices) == 1)
        pairs.append(choices.pop())
    for i, d in enumerate((low, high)):
        require(sum(comb(exterior, k)*pair[i] for k, pair in enumerate(pairs))
                == comb(4+exterior, d))
    require(pairs == [(b, a) for a, b in reversed(pairs)])
    # Multiplication from degrees one and three to degree four is perfect.
    cubics = list(combinations(range(4), 3))
    matrix = [[int(i not in term) for term in cubics] for i in range(4)]
    require(all(sum(row) == 1 for row in matrix))
    require(all(sum(column) == 1 for column in zip(*matrix)))
    return tuple(pairs)


def incidence():
    """Coefficients of P_0 and P_0 composed with itself in (11)."""
    coeff = [1]
    for a, b in ((2, 1), (1, 2), (1, 1)):
        line = [0]*(len(coeff)+1)
        for i, t in enumerate(coeff):
            line[i] += a*t
            line[i+1] += b*t
        coeff = line
    require(coeff == [2, 7, 7, 2])
    degree = 3*coeff[-1]
    composed = [3*c*c for c in coeff]
    residual = [u-2*degree*c for u, c in zip(composed, coeff)]
    require(residual == [-12, 63, 63, -12])
    return degree, tuple(residual), 3*degree**2


def path():
    """Check all nonconstant coefficients through order three over Z[zeta].

    Store each scalar a+b*zeta as (a,b). For integral calculations store
    3*C_i and 3*U_i in place of C_i and U_i from the lift.
    """
    zero = (0, 0)
    roots = ((1, 0), (0, 1), (-1, -1))
    colors = (0, 1, 0, 2, 0, 1, 0)
    dim = range(len(colors))
    D = [roots[i] for i in colors]
    mu = (1, -3, 2)
    partial = [sum(mu[i] for i in colors[:j]) for j in range(1, 8)]
    require(partial == [1, -2, -1, 1, 2, -1, 0])

    def add(*terms):
        return tuple(sum(u) for u in zip(*terms))

    def scale(a, k):
        return a[0]*k, a[1]*k

    def sub(a, b):
        return add(a, scale(b, -1))

    def mul(a, b):
        x, y = a
        u, v = b
        return x*u-y*v, x*v+y*u-y*v

    def table(entry):
        return [[entry(i, j) for j in dim] for i in dim]

    def entry(A, B, i, j):
        return add(*(mul(A[i][k], B[k][j]) for k in dim))

    def bracket(A, B):
        return table(lambda i, j: sub(entry(A, B, i, j), entry(B, A, i, j)))

    def linear(x, y):
        L = table(lambda i, j: zero)
        for i in range(6):
            L[i][i+1] = (x, 0)
            L[i+1][i] = scale(sub(D[i], D[i+1]), y*partial[i])
        return L

    def quadratic(L):
        return table(lambda i, j: add(*(
            mul(add(D[i], D[k], D[j]), mul(L[i][k], L[k][j])) for k in dim)))

    C = [quadratic(linear(1, 0)), quadratic(linear(0, 1))]
    require(any(x != zero for row in bracket(*C) for x in row))

    def correction(A, L):
        R = bracket(A, L)
        U = table(lambda i, j: zero)
        for i, j in product(dim, repeat=2):
            a, b = sub(D[i], D[j])
            if (a, b) != zero:
                # A nonzero difference of distinct cube roots has norm 3.
                u, v = mul(R[i][j], (a-b, -b))
                require(u % 3 == v % 3 == 0)
                U[i][j] = u//3, v//3
            require(mul((a, b), U[i][j]) == R[i][j])
        return U

    # A grid of size four detects every polynomial of degree at most three.
    for x, y in product(range(4), repeat=2):
        L = linear(x, y)
        L2 = table(lambda i, j: entry(L, L, i, j))
        M = quadratic(L)
        U, V = [correction(A, L) for A in C]
        d1, d2 = scale((4, 5), x*y), scale((1, 5), x*y)
        for i, j in product(dim, repeat=2):
            require(mul(L[i][j], add(mul(D[i], D[i]), mul(D[i], D[j]),
                                     mul(D[j], D[j]))) == zero)
            require(all(mul(sub(D[i], D[j]), A[i][j]) == zero for A in C))
            target = sub(d1, mul(D[i], d2)) if i == j else zero
            require(M[i][j] == add(target, scale(C[0][i][j], x*x),
                                   scale(C[1][i][j], y*y)))
            require(add(entry(L2, L, i, j), mul(d2, L[i][j])) ==
                    add(scale(U[i][j], x*x), scale(V[i][j], y*y)))
    return tuple(partial)



def main():
    print("Incidence degree, residual coefficients and multiple", *incidence())
    print("Path sums and cubic identity", path())
    print("Fourth term, third term and correction", *pole())
    a, b, c = cycle()
    print("Coefficient of xyv after subtraction", a, "a^3 e +", b, "a^2 b c")
    print("After ae = -bc", c, "a^2 b c")
    print("Supports on at most three vertices and four-cycles", *supports())
    print("Dimensions for G - w^3", sectors(1))
    print("Dimensions after adjoining three cubes", sectors(3))


if __name__ == "__main__":
    main()
