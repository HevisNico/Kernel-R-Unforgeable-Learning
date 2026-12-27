"""Exact multiplication tests for double covers of curves. Python 3.10+.

Run python3 curve_checks.py and python3 -m doctest curve_checks.py.
These tests concern the multiplication maps, not the analytic period germs.
"""

from math import gcd


def require(condition):
    if not condition:
        raise ArithmeticError("curve check failed")


class Span:
    """Incremental row space over Q by primitive integer row operations."""

    def __init__(self, width):
        self.width = width
        self.pivots = {}

    def add(self, row):
        v = list(row)
        require(len(v) == self.width)
        for j in range(self.width):
            if not v[j]:
                continue
            if j not in self.pivots:
                g = gcd(*v)
                self.pivots[j] = [n // g for n in v]
                return
            u = self.pivots[j]
            g = gcd(u[j], v[j])
            a, b = u[j] // g, v[j] // g
            v = [a * x - b * y for x, y in zip(v, u)]

    def rank(self):
        return len(self.pivots)


def vanishing(nodes):
    """Coefficients of the monic product of x minus each node, low to high.

    >>> vanishing([2, 3])
    [6, -5, 1]
    """
    poly = [1]
    for node in nodes:
        poly = [a - node * b for a, b in zip([0] + poly, poly + [0])]
    return poly


def binary_prefixes(h, a, b):
    """Multiply by all binary forms of degree h-1, in one affine chart.

    >>> binary_prefixes(3, 5, 2)
    [3, 6, 9, 12, 13]
    """
    require(h >= 2 and a >= 0 and b >= 0)
    # The split model has two summands of degrees a,b. The two pencil
    # generators vanish at disjoint nodes in their respective summands.
    # Their image is the kernel of evaluation at those a+b nodes.
    groups = [range(a), range(a, a+b)]
    polynomials = [vanishing(g) for g in groups]
    space = Span(2*h+a+b)
    ranks = []

    def section(pair):
        for i in range(h):
            row = []
            for v, g in zip(pair, groups):
                require(len(v) <= len(g) + 1)
                row += [0]*i + v + [0]*(len(g)+h-i-len(v))
            space.add(row)
        ranks.append(space.rank())

    section([polynomials[0], []])
    section([[], polynomials[1]])
    for start in range(0, a+b, h):
        block = range(start, min(a+b, start+h))
        # Nonzero on the block and zero elsewhere, with no interpolation
        # denominators. A block can meet both summands.
        pair = [vanishing(v for v in group if v not in block)
                if any(v in block for v in group) else [] for group in groups]
        section(pair)
    require(ranks == [min(j*h, 2*h+a+b) for j in range(1, len(ranks)+1)])
    return ranks


def functions(n):
    """Monomials x^i y^j with only a pole at infinity of order at most n."""
    return [(i, j) for j in (0, 1) for i in range(n//2+1) if 2*i+3*j <= n]


def elliptic_prefixes(p):
    """Multiply sections on y^2=x^3-x with nontrivial two-torsion (0,0).

    >>> elliptic_prefixes(4)
    [5, 10, 11, 12]
    """
    require(p >= 4)
    # M = O(p O), alpha = O(T-O), T = (0,0). The additional monomial
    # y/x has simple poles at T and O. A section is a list of monomials.
    base = functions(p)
    pole = (-1, 1)
    twisted = functions(p-1) + [pole]
    target = functions(2*p-1) + [pole]
    require((len(base), len(twisted), len(target)) == (p, p, 2*p))
    top, = [m for m in twisted if 2*m[0]+3*m[1] == p-1]
    one = (0, 0)
    pencil = [[one], [top, pole]]
    sections = pencil + [[m] for m in twisted if m not in (one, pole)]
    require(len(sections) == p)
    space = Span(3*p)
    ranks = []
    for section in sections:
        # Products with H^0(M) land in H^0(M^2 alpha).
        for i, j in base:
            row = [0]*(3*p)
            for k, l in section:
                if j+l == 2:
                    row[target.index((i+k+3, 0))] += 1
                    row[target.index((i+k+1, 0))] -= 1
                else:
                    row[target.index((i+k, j+l))] += 1
            space.add(row)
        # The remaining canonical section gives the separate H^0(M alpha)
        # component, which receives just the chosen subspace.
        row = [0]*(3*p)
        for m in section:
            row[2*p + twisted.index(m)] += 1
        space.add(row)
        ranks.append(space.rank())
    require(ranks == [p+1] + [2*p+j for j in range(2, p+1)])
    return ranks


def run():
    models = prefixes = 0
    for h in range(2, 13):
        for d in range(3, 15):
            p, c = h-1+d, 3*h-3+d
            # Every nonnegative split up to swapping summands. Some
            # splittings need not occur for a specified geometric cover.
            for b in range((p-2)//2+1):
                ranks = binary_prefixes(h, p-2-b, b)
                require(len(ranks) == (c+h-1)//h and ranks[-1] == c)
                models += 1
                prefixes += len(ranks)
    print("Binary split models and prefix ranks", (models, prefixes))
    counts = [elliptic_prefixes(p) for p in range(4, 25)]
    print("Elliptic models and prefix ranks", (len(counts), sum(map(len, counts))))
    print("Elliptic ranks for p = 6", counts[2])
    print("Largest tested gap between q and the dimension bound", len(counts[-1])-3)


if __name__ == "__main__":
    run()
