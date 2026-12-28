"""Exact calculations for the persistent trace.

>>> coefficients()
(Fraction(-1, 3), Fraction(-1, 243), Fraction(-170, 137781), Fraction(-4, 729))
>>> determinant()
Fraction(680, 73222472421)
>>> ranks((1, 2, 3))
((0, 447), (1, 367), (4, 295), (6, 231), (7, 175))
>>> brackets()
(1, 4, 9, 16, 25)
>>> factors()
(18, 108, 972)
>>> alternating()
319200
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial, prod


def require(test):
    if not test:
        raise ArithmeticError("identity failed")


def rows():
    """Compute (5) with the pole factorials left in until the last step."""
    out = [[{} for j in range(5)] for n in range(8)]
    for n in range(8):
        for i in range(n + 1):
            for j in range(n - i + 1):
                a = (i, j, n - i - j)
                word = [n] + [n - k for k in a]
                pole = 2 + n
                c = Q((-1)**n * factorial(n + 1), prod(map(factorial, a)))
                for t, sign in enumerate((1, -1, -1, -1)):
                    while word[t] >= 3:
                        c *= Q(sign * (word[t] - 2), 3 * (pole - 1))
                        word[t] -= 3
                        pole -= 1
                if 2 in word:
                    continue
                require((pole, sum(word)) in ((2, 0), (3, 3)))
                column = 0 if pole == 2 else 1 + word.index(0)
                out[n][column][a] = c if pole == 2 else c / 6
    return out


def coefficients():
    """Compare every monomial at the three new orders and at order six."""
    data = rows()
    c, d, e, f = -Q(25, 275562), -Q(25, 39366), -Q(5, 19683), -Q(40, 19683)
    for i in range(3):
        def word(u, v, w):
            a = (1 + 3*u, 3*v, 3*w)
            return a[-i:] + a[:-i]

        require(data[1][i+2] == {word(0, 0, 0): -Q(1, 3)})
        require(data[4][i+2] == {word(1, 0, 0): Q(1, 243),
                                 word(0, 1, 0): Q(2, 243),
                                 word(0, 0, 1): Q(2, 243)})
        require(data[7][i+2] == {word(2, 0, 0): c, word(1, 1, 0): d,
                                 word(1, 0, 1): d, word(0, 2, 0): e,
                                 word(0, 0, 2): e, word(0, 1, 1): f})
    require(data[6][1] == {(2, 2, 2): -Q(4, 729)})
    for n, line in enumerate(data):
        require(not line[1] or n == 6)
        require(not any(line[2:]) or n in (1, 4, 7))
    return -Q(1, 3), -Q(1, 243), c - d - e + f, data[6][1][2, 2, 2]


def sign(order):
    return (-1)**sum(x > y for i, x in enumerate(order) for y in order[i+1:])


def multiply(a, b):
    result = defaultdict(Q)
    for x, u in a.items():
        for y, v in b.items():
            result[tuple(i + j for i, j in zip(x, y))] += u * v
    return dict(result)


def determinant():
    data = rows()
    total = defaultdict(Q)
    for p in permutations(range(5)):
        term = {(0, 0, 0): sign(p)}
        for n, j in zip((0, 1, 4, 6, 7), p):
            term = multiply(term, data[n][j])
        for a, v in term.items():
            total[a] += v
    factor = Q(680, 73222472421)
    expected = {p: factor*sign(p) for p in permutations((3, 6, 9))}
    require({k: c for k, c in total.items() if c} == expected)
    return factor


def rank(matrix):
    a = [list(map(Q, row)) for row in matrix]
    r = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        h = a[r][j]
        a[r] = [x / h for x in a[r]]
        for i in range(r + 1, len(a)):
            a[i] = [x - a[i][j]*y for x, y in zip(a[i], a[r])]
        r += 1
    return r


def ranks(direction):
    """For rational inputs the rational row ranks already give (6)."""
    table = []
    changes = []
    for n, row in enumerate(rows()):
        table.append([sum(value * prod(x**k for x, k in zip(direction, a))
                          for a, value in col.items()) for col in row])
        m = rank(table)
        if not changes or changes[-1][1] != (23 - 2*m)**2 + 6:
            changes.append((n, (23 - 2*m)**2 + 6))
    return tuple(changes)


def brackets():
    dimensions = []
    for m in range(1, 6):
        def unit(i, j):
            return [int((x, y) == (i, j))
                    for x, y in product(range(m), repeat=2)]

        basis = [unit(0, 0)]
        for i in range(1, m):
            basis.extend((unit(i, 0), unit(0, i)))
            for j in range(1, m):
                basis.append([x - int(i == j)*y
                              for x, y in zip(unit(i, j), unit(0, 0))])
        dimensions.append(rank(basis))
        require(dimensions[-1] == m*m)
    return tuple(dimensions)


def factors():
    # Coefficients of P_0 ordered by the first exponent.
    p = [1]
    for x, y in ((2, 1), (1, 2), (1, 1)):
        p = [y*a + x*b for a, b in zip(p + [0], [0] + p)]
    require(p == [2, 7, 7, 2])
    incidence = p[0]*3
    return 3*incidence, 3*incidence**2, 9*3*incidence**2


def reshuffle():
    """Test (14) with a nondiagonal integral similarity."""
    f = ((2, -1, -1, -1), (1, 2, -1, 1), (1, 1, 2, -1), (1, -1, 1, 2))
    n = len(f)
    for i, j in product(range(n), repeat=2):
        require(sum(x*y for x, y in zip(f[i], f[j])) == 7*(i == j))

    def exterior(i, a, j, b):
        return f[i][j]*f[a][b] - f[i][b]*f[a][j]

    for i, j, k, l in product(range(n), repeat=4):
        value = sum(exterior(i, a, j, b)*exterior(k, a, l, b)
                    for a, b in product(range(n), repeat=2))
        require(value == 7*(n-2)*f[i][j]*f[k][l] + 49*(i == k)*(j == l))
    return n**4


def alternating(n=22):
    """Expand the last two minors sparsely, without assuming j=b or k=c."""
    # By permutation symmetry it suffices to fix the row (0, 1, 2).
    indices = range(n)
    value = 0
    for i, j, k in permutations(range(3)):
        if i != 0:
            continue
        for d, e in permutations(indices, 2):
            rows = ((1, d, e), (2, d, e))
            if any(len(set(row)) < 3 for row in rows):
                continue
            for u, l, m in permutations(rows[0]):
                if u != j or set((k, l, m)) != set(rows[1]):
                    continue
                value += (sign((i, j, k))*sign(rows[0])*sign((j, l, m))
                          * sign(rows[1])*sign((k, l, m)))
    return (n-1)*(n-2)*value


def main():
    print("Leading coefficients, then order six", coefficients())
    print("Determinant factor", determinant())
    print("Changes for (1, 2, 3)", ranks((1, 2, 3)))
    count = 0
    for d in product(range(-2, 3), repeat=3):
        if not any(d):
            continue
        r = len(set(d) - {0})
        full = int(all(d))
        expected = max(1 + 3*(r-1), 6*full), (23-2*(1+r+full))**2 + 6
        require(ranks(d)[-1] == expected)
        count += 1
    print("Rational directions checked", count)
    print("Lie algebra ranks", brackets())
    print("Integral factors", factors())
    print("Reshuffled entries checked in dimension four", reshuffle())
    for n in range(4, 23):
        require(alternating(n) == 2*(n-1)*(n-2)**2*(n-3))
    print("Alternating coefficient before the power of seven", alternating())


if __name__ == "__main__":
    main()
