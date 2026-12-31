"""Exact checks for Must seven sheets share a coordinate?

>>> genera(6, 1)
(1, 2)
>>> genera(5, 0)
(0, 1)
>>> scroll()
(-43, -133)
>>> lines()
(27, 9, 81)
>>> planes()
(3, -1, 9, 21)
>>> frame()
True
>>> len(residuals()), len(mixed())
(10, 7)
"""

from collections import Counter
from itertools import combinations, product
from math import comb


WEIGHTS = (4, 2, 1)


def require(condition):
    if not condition:
        raise ArithmeticError("identity failed")


def genera(sections, lower):
    """The dual wedge has degree 6b + 21(s-b), with b = 6+g."""
    bound = 21*sections//(21-6)-6
    require(all((6*(6+g)+21*(sections-6-g) >= 0) == (g <= bound)
                for g in range(bound+2)))
    return tuple(range(lower, bound+1))


def associator():
    """Cancel the five associators as signed sums of bracketed words."""
    def terms(a, b, c):
        return [((a, b), c), (a, (b, c))]

    a, b, c, d = "abcd"
    expr = Counter()
    for sign, words in [
            (1, terms((a, b), c, d)),
            (-1, terms(a, (b, c), d)),
            (1, terms(a, b, (c, d))),
            (-1, [(a, w) for w in terms(b, c, d)]),
            (-1, [(w, d) for w in terms(a, b, c)])]:
        expr[words[0]] += sign
        expr[words[1]] -= sign
    require(len(expr) == 5 and not any(expr.values()))


def coefficient(n, k):
    """Coefficient of H^k in (1+H)^n/(1+3H)."""
    return sum(comb(n, j)*(-3)**(k-j) for j in range(k+1))


def intersections(n):
    """Linear n-planes whose triple is a linear section of a cubic 2n-fold."""
    square = coefficient(n+1, n)
    cross, remainder = divmod(1-square, 2)
    require(remainder == 0)
    return square, cross


def scroll():
    """H^5 = 7 and H^4 F = 1 on the fivefold scroll."""
    pure = coefficient(7, 5)
    mixed = -2*coefficient(7, 4)+7*coefficient(6, 4)
    require((pure, mixed) == (-12, 41))
    square, cross = intersections(5)
    require((square, cross) == (-21, 11))
    central = sum(x*y*(square if i == j else cross)
                  for i, x in enumerate(WEIGHTS)
                  for j, y in enumerate(WEIGHTS))
    require(7*pure+mixed != central)
    return 7*pure+mixed, central


def line(p, a, b):
    """Normalised Pluecker coordinates in sixth-root exponents, None for zero.

    With eta a primitive sixth root, z=eta^(2a) x_p and
    x_(p+1) = eta^(3+2b) x_(p+2). The z coordinate is last.
    """
    u = {p: 0, 3: 2*a}
    v = {(p+1) % 3: (3+2*b) % 6, (p+2) % 3: 0}
    require((3*u[3]) % 6 == 0 and 3*v[(p+1) % 3] % 6 == 3)
    minors = []
    for i, j in combinations(range(4), 2):
        if i in u and j in v:
            minors.append(u[i]+v[j])
        elif j in u and i in v:
            minors.append(3+u[j]+v[i])
        else:
            minors.append(None)
    first = next(t for t in minors if t is not None)
    return tuple(None if t is None else (t-first) % 6 for t in minors)


def lines():
    """Each orbit has a fixed second equation and three distinct first ones."""
    triples = [{line(p, a, b) for a in range(3)}
               for p, b in product(range(3), repeat=2)]
    all_lines = set.union(*triples)
    roots = {(3+2*i) % 6 for i in range(3)}
    require(all(3*r % 6 == 3 for r in roots))
    require(all(len(t) == 3 for t in triples) and len(all_lines) == 27)
    return len(all_lines), len(triples), len(all_lines)*len(roots)


def planes():
    square, cross = intersections(2)
    degree = sum(WEIGHTS)
    matched = WEIGHTS[0]*square+sum(WEIGHTS[1:])*cross
    require(matched > degree and 3*degree < lines()[0])
    return square, cross, matched, 3*degree


def residuals():
    """Enumerate all sub-sums and check the intersection test for each label."""
    square, cross = intersections(2)
    available = []
    for b in product(*(range(w+1) for w in WEIGHTS)):
        d = sum(b)
        tests = [square*x+cross*(d-x) for x in b]
        require(all((n > d) == (2*x > d) for x, n in zip(b, tests)))
        if max(tests) > d:
            require(3*d < 27)
            continue
        removed = tuple(w-x for w, x in zip(WEIGHTS, b))
        excess = removed[0]-sum(removed[1:])
        require(excess == 1+d-2*b[0] and excess >= 1)
        available.append(b)
    return available


def frame():
    """Check all four-element subsets and the derivative in Z[zeta]."""
    from itertools import permutations

    def mul(a, b):
        x, y = a
        u, v = b
        return x*u-y*v, x*v+y*u-y*v

    def cube(a):
        return mul(mul(a, a), a)

    zero, one, z = (0, 0), (1, 0), (0, 1)
    forms = [(one, one, zero, zero), (zero, one, one, zero),
             (zero, zero, one, one), (z, zero, zero, one),
             (one, z, zero, zero)]
    for rows in combinations(forms, 4):
        x, y = zero
        for perm in permutations(range(4)):
            count = sum(i > j for i, j in combinations(perm, 2))
            term = ((-1)**count, 0)
            for row, col in zip(rows, perm):
                term = mul(term, row[col])
            x, y = x+term[0], y+term[1]
        require((x, y) != zero)
    require(cube((2, -1)) != cube((3, 1)))
    return True


def mixed():
    """Require the removed part to have more than one nonzero entry."""
    out = []
    for b in residuals():
        a = tuple(w-x for w, x in zip(WEIGHTS, b))
        if sum(x > 0 for x in a) >= 2:
            require(a[0] > a[1]+a[2] >= 1 and sum(a) >= 3)
            out.append(b)
    return out


if __name__ == "__main__":
    print("Genera for six sections and nontrivial restriction", genera(6, 1))
    print("Genera for five additional sections", genera(5, 0))
    associator()
    print("Four-input associator identity verified")
    print("Scroll and weighted linear section", scroll())
    print("Lines, orbits and matched plane pairs", lines())
    print("Plane square, cross term, matched intersection and cut degree", planes())
    print("Residual weights passing the test", len(residuals()))
    print("Dual frame and derivative verified", frame())
    print("Residual weights passing both tests", len(mixed()))
    for weights in residuals():
        print(weights, "mixed" if weights in mixed() else "pure removed part")
