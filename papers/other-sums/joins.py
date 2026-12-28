"""Subtract a join of two marked lines from the degree-seven class.

>>> rank.PRIME, rank.ZETA, rank.ORDER
(1009, 374, 6)
>>> profile(rank.pairing(*rank.arc()))
(6, 8, 12, 14, 22, 22, 28)
>>> direction(0, 0), direction(0, 1)
((12, 14, 16, 20, 27), (12, 14, 18, 20, 28))
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"positive-graphs"))
import rank


P, Z = rank.PRIME, rank.ZETA
ROOTS = (1, Z, Z*Z % P)
LINES = tuple(product(range(3), ROOTS, ROOTS))
PAIRS = tuple(combinations(range(8), 2))


def profile(series):
    """Count pivots through each order by unit elimination and division by t."""
    series = [[list(row) for row in m] for m in series]
    height, width = len(series[0]), len(series[0][0])
    count = 0
    bounds = []
    while series:
        while count < min(height, width):
            pivot = next(((i, j) for i in range(count, height)
                          for j in range(count, width) if series[0][i][j]), None)
            if pivot is None:
                break
            u, v = pivot
            for m in series:
                m[count], m[u] = m[u], m[count]
                for row in m:
                    row[count], row[v] = row[v], row[count]
            inv = pow(series[0][count][count], -1, P)
            for i in range(count+1, height):
                for a, m in enumerate(series):
                    c = inv*m[i][count] % P
                    if not c:
                        continue
                    for b in range(len(series)-a):
                        row = series[a+b][i]
                        top = series[b][count]
                        for j in range(count, width):
                            row[j] = (row[j]-c*top[j]) % P
            count += 1
        bounds.append(count)
        series.pop(0)
    return tuple(bounds)


def line_forms(series, sign, order):
    """Pair a degree-two word with the marked line in one block."""
    block = rank.block(series, sign)
    out = []
    for i, a, b in LINES:
        i, j, k = i+1, (i+1) % 3+1, (i+2) % 3+1
        table = {}
        for u, v in product(range(4), repeat=2):
            word = tuple(int(u == h)+int(v == h) for h in range(4))
            values = [0]*(order+1)
            for (r, e), coeff in block(word).items():
                if r > order or e[0]+e[i] != 1 or e[j]+e[k] != 1:
                    continue
                values[r] += coeff*pow(a, 1+e[0], P)*pow(-b, 1+e[j], P)
            table[u, v] = tuple(x % P for x in values)
        out.append(table)
    return out


@lru_cache(None)
def tables(order):
    first, second = rank.arc()
    target = [[[(3+Z)*a % P for a in row] for row in m]
              for m in rank.pairing(first, second)[:order+1]]
    return target, line_forms(first, -1, order), line_forms(second, 1, order)


def difference(i, j, order=4, sign=1):
    """The join contributes the negative of the product of the two tables."""
    target, left, right = tables(order)
    out = [[row[:] for row in m] for m in target]
    for h, row in enumerate(PAIRS):
        for k in range(h+1):
            u, v, w, x = sorted(row+PAIRS[k])
            if not v < 4 <= w:
                continue
            f, g = left[i][u, v], right[j][w-4, x-4]
            for t, m in enumerate(out):
                a = sum(f[r]*g[t-r] for r in range(t+1))
                m[h][k] = m[k][h] = (m[h][k]+sign*a) % P
    return out


def direction(i, j):
    return profile(difference(i, j))


def all_joins(sign=1):
    return Counter(profile(difference(i, j, sign=sign)) for i, j in product(range(27), repeat=2))


if __name__ == "__main__":
    counts = all_joins()
    rank.require(counts == all_joins(-1))
    rank.require(counts == {(12, 14, 16, 20, 27): 81, (12, 14, 18, 20, 28): 648})
    for key in sorted(counts):
        print("Pivots through order four", key, "pairs", counts[key])
