"""Independent exact checks for Section 15. Python 3.10+."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod


def require(condition):
    if not condition:
        raise ArithmeticError("check failed")


def weights(nodes, x):
    """Cardinal interpolation coefficients for evaluation at x.

    >>> weights((0, 1, 2), 4)
    (Fraction(3, 1), Fraction(-8, 1), Fraction(6, 1))
    """
    return tuple(Q(prod(x - k for k in nodes if k != j),
                   prod(j - k for k in nodes if k != j)) for j in nodes)


def small_grids():
    """Exhaust all nontrivial interpolation sizes on grids up to nine points."""
    cases = 0
    for n in range(2, 9):
        grid = range(n + 1)
        for r in range(2, n + 1):
            bound = sum(map(abs, weights(range(r), n)))
            worst = 0
            for nodes in combinations(grid, r):
                for x in grid:
                    worst = max(worst, sum(map(abs, weights(nodes, x))))
                    cases += 1
            require(worst == bound)
    return cases


def grid_bound():
    """Maximise each cardinal weight without enumerating subsets.

    >>> grid_bound()
    2911599583035391
    """
    grid, indices = range(37), range(20)
    # Reflect to x >= 18. Given m_j = m, each other node k contributes
    # |x-k| / |m-k|. Choosing the largest j factors to the left and the
    # largest 19-j to the right maximises this single weight exactly.
    maxima = [0] * 20
    for x in range(18, 37):
        for m in grid:
            left = sorted((Q(abs(x-k), m-k) for k in grid if k < m), reverse=True)
            right = sorted((Q(abs(x-k), k-m) for k in grid if k > m), reverse=True)
            for j in indices:
                if len(left) >= j and len(right) >= 19-j:
                    value = prod(left[:j]) * prod(right[:19-j])
                    maxima[j] = max(maxima[j], value)
    # The same endpoint configuration attains all twenty maxima at once.
    require(maxima == list(map(abs, weights(indices, 36))))
    norm = sum(maxima)
    require(norm == 2911599583035391)
    return int(norm)


def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def limit_chart():
    """Recover every entry of a limiting normalised matrix by Cramer's rule.

    >>> limit_chart()
    24
    """
    # Transform x^2+1, x^5-x, x^7-2x^3 by L U(n) on the grid 0,...,7.
    # Distinct derivative orders give degree at most 2+5+7-(0+1+2) = 11.
    nodes = (1, 4, 6)
    columns = ((2, 0, 1), (5, 1, -1), (7, 3, -2))

    def row(i, n):
        def power(d):
            return sum(comb(i, k) * comb(d, k) * n**(d-k) for k in range(d + 1))
        return tuple(power(d) + c * power(e) for d, e, c in columns)

    tables = [[row(i, n) for i in range(8)] for n in range(13)]

    def leading(rows):
        values = [det3(*(table[i] for i in rows)) for table in tables]
        for _ in range(11):
            values = [b - a for a, b in zip(values, values[1:])]
        require(values[0] == values[1])
        return values[0]  # 11! times the leading coefficient

    denominator = leading(nodes)
    require(denominator != 0)
    for x in range(8):
        for j, target in enumerate(weights(nodes, x)):
            replaced = nodes[:j] + (x,) + nodes[j + 1:]
            require(Q(leading(replaced), denominator) == target)
    return 8 * len(nodes)


if __name__ == "__main__":
    print("Small-grid evaluations", small_grids())
    print("Maximum row sum on the 37-point grid", grid_bound())
    print("Limiting matrix entries checked", limit_chart())
