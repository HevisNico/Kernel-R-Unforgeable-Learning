"""Finite checks for Can the exterior pencil move?

>>> weights()
((3, 1, 0), (4, 2, 1))
>>> degrees()
((4, 1), (7, 4, 1))
>>> lines()
(27, 9, 10, 16)
>>> planes()
(27, 36, 6)
>>> sixfold()
(6, 14, 26, 40, 62, 84, 112)
"""

from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"positive-graphs"))
import rank


def require(condition):
    if not condition:
        raise ArithmeticError("identity failed")


def weights():
    """s_a = (a0-a2)+(a1-a2)zeta must be rationally proportional to 3+zeta."""
    hits = []
    for a, b, c in product(range(5), range(3), range(2)):
        if a-c != 3*(b-c):
            continue
        require(b-c in (0, 1))
        if b != c:
            hits.append((a, b, c))
    return tuple(hits)


def degrees():
    """Check the exceptional degree and the bounds on the base cut."""
    possible = []
    for w in weights():
        n = sum(w)
        possible.append(tuple(range(n, 0, -3)))
        for v in product(*(range(i+1) for i in w)):
            k = sum(v)
            if v[0] <= v[1]+v[2] or k == n:
                continue
            require(4*v[0]-k > k and 3*k < 27)
            require(k < 4+3 and 4+4 > n)
    return tuple(possible)


# Use the prime field with seven elements and all three cube roots of unity.
ROOTS = (1, 2, 4)
LABELS = tuple(product(range(3), ROOTS, ROOTS))


def dimension(rows):
    """Row reduction over the field with seven elements."""
    work = [[t % 7 for t in row] for row in rows]
    r = 0
    for j in range(len(work[0])):
        i = next((i for i in range(r, len(work)) if work[i][j]), None)
        if i is None:
            continue
        work[r], work[i] = work[i], work[r]
        inv = pow(work[r][j], -1, 7)
        top = [(t*inv) % 7 for t in work[r]]
        for k in range(r+1, len(work)):
            a = work[k][j]
            work[k] = [(x-a*y) % 7 for x, y in zip(work[k], top)]
        r += 1
    return r


def line(i, a, b):
    """Spanning vectors in x0, x1, x2, z order."""
    u, v = [0, 0, 0, a], [0, 0, 0, 0]
    u[i] = 1
    v[(i+1) % 3], v[(i+2) % 3] = -b, 1
    return [u, v]


def lines():
    for label in LABELS:
        clusters = {}
        for other in LABELS:
            if other == label:
                continue
            r = dimension(line(*label)+line(*other))
            require(r in (3, 4))
            clusters.setdefault((other[0], other[2]), []).append(r)
        require(len(clusters) == 9)
        require(sorted(clusters[label[0], label[2]]) == [3, 3])
        require(all(sorted(v) == [3, 4, 4] for v in clusters.values()
                    if len(v) == 3))
        require(sum(v.count(3) for v in clusters.values()) == 10)
        require(sum(v.count(4) for v in clusters.values()) == 16)
    return len(LABELS), len(clusters), 10, 16


def planes():
    """Verify each first variation on a polynomial basis, then all seven-sets."""
    for i, a, b in LABELS:
        j, k = (i+1) % 3, (i+2) % 3
        for p in range(3):
            d = [int(x == p) for x in range(3)]
            dz = -(d[j]-b*d[k])*pow(3*a, -1, 7)
            dx = -a*d[i]*pow(3*b, -1, 7)
            # Coefficients of x_i^2 x_k and x_i x_k^2 in B0 + t z d.
            require((3*a*a*dz+a*(d[j]-b*d[k])) % 7 == 0)
            require((-3*b*b*dx-a*b*d[i]) % 7 == 0)
            require((dx+a*d[i]*pow(3*b, -1, 7)) % 7 == 0)
    rows = []
    for i, b in product(range(3), ROOTS):
        row = [0]*6
        row[(i+1) % 3], row[(i+2) % 3] = 1, b
        row[i+3] = pow(3*b, -1, 7)
        rows.append(row)
    require(min(dimension([r[:3] for r in group])
                for group in combinations(rows, 4)) == 3)
    ranks = [dimension(group) for group in combinations(rows, 7)]
    require(min(ranks) == 6)
    return len(LABELS), len(ranks), min(ranks)


def sixfold():
    """Recompute the original sixfold integration with its stored arc."""
    matrices = rank.pairing(*rank.arc())
    ranks = tuple(rank.rank(rank.toeplitz(matrices, j)) for j in range(7))
    inc = [a-b for a, b in zip(ranks, (0,)+ranks)]
    require(inc[-1] == 28 and sum(28-i for i in inc) == 84)
    return ranks


if __name__ == "__main__":
    print("Selected component weights", weights())
    print("Degrees before the primitive test", degrees())
    print("Lines, triples, neighbours, skew lines", lines())
    print("First variations, choices of seven planes, minimum rank", planes())
    print("Sixfold ranks", sixfold())
