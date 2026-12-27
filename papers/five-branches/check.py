"""Exact checks for Can five branches force the mixed terms? Python 3.10+."""

from itertools import combinations, combinations_with_replacement
from math import comb


def require(condition):
    if not condition:
        raise ArithmeticError("check failed")


def mixed(degree):
    """Mixed monomials in twenty variables."""
    return [c for c in combinations_with_replacement(range(20), degree)
            if c[0] < 10 <= c[-1]]


def graphs():
    """Columns of two graphs of alternating maps."""
    for scales in [(1,)*5, (2, 3, 4, 5, 6)]:
        cols = []
        for i in range(10):
            c = [0]*20
            c[i] = 1
            c[10+(i ^ 1)] = (1 if i % 2 else -1)*scales[i//2]
            cols.append(c)
        yield cols


def last_frame():
    """The first four-plane gives five squares."""
    cols = []
    for i in range(4):
        c = [0]*20
        c[2*i] = c[2*i+10] = c[8] = c[18] = 1
        cols.append(c)
    return cols


def points(cols, d):
    yield from cols
    for a, b in combinations(cols, 2):
        yield [x+y for x, y in zip(a, b)]
        if d == 3:
            yield [x-y for x, y in zip(a, b)]
    if d == 3:
        for a, b, c in combinations(cols, 3):
            yield [x+y+z for x, y, z in zip(a, b, c)]


def packed(v, basis):
    """Little-endian base 64 digits. Each digit represents a residue mod 7."""
    if len(basis[0]) == 2:
        vals = [v[i]*v[j] % 7 for i, j in basis]
    else:
        vals = [v[i]*v[j]*v[k] % 7 for i, j, k in basis]
    out = 0
    for x in reversed(vals):
        out = 64*out+x
    return out


class Rows:
    """Echelon form with three spare bits per entry."""

    def __init__(self, n):
        self.n = n
        self.mask = 7*((1 << (6*n))-1)//63
        self.pivots = {}

    def add(self, row):
        for i in range(self.n):
            t = (row & 7) % 7
            if t:
                if i not in self.pivots:
                    self.pivots[i] = (pow(t, -1, 7), row)
                    return
                inv, pivot = self.pivots[i]
                row += (-t*inv % 7)*pivot
                # Digits <= 49. Fold twice using 8 = 1 mod 7.
                for _ in range(2):
                    row = (row & self.mask)+((row >> 3) & self.mask)
                require((row & 7) in (0, 7))
            row >>= 6

LOWER = (
    "146660203633536103063346605325614020005403513",
    "504163341215163203645015562052554346512243643",
    "460315633512456552035406146323503025644435114",
)


def more_graphs():
    for digits in LOWER:
        require(len(digits) == 45)
        cols = [[0]*10 for _ in range(10)]
        for (i, j), t in zip(combinations(range(10), 2), digits):
            cols[i][j] = int(t)
            cols[j][i] = -int(t)
        yield [[int(i == j) for j in range(10)]+row for i, row in enumerate(cols)]


def ordinary(rows):
    """Independent elimination on lists of residues."""
    pivots = {}
    for row in rows:
        a = list(row)
        for i in range(len(a)):
            if not a[i]:
                continue
            if i not in pivots:
                inv = pow(a[i], -1, 7)
                pivots[i] = [x*inv % 7 for x in a]
                break
            a = [(x-a[i]*y) % 7 for x, y in zip(a, pivots[i])]
    return len(pivots)


def ranks(d, seven=False):
    """Cumulative ranks on the mixed monomials.

    >>> ranks(2)
    (55, 95, 100)
    >>> counts()
    (100, 640, 5, 12)
    """
    basis = mixed(d)
    m = Rows(len(basis))
    out, lists = [], []
    tests = [*graphs()]
    tests.extend(more_graphs() if seven else [last_frame()])
    for cols in tests:
        for p in points(cols, d):
            m.add(packed(p, basis))
            if d == 2:
                lists.append([p[i]*p[j] % 7 for i, j in basis])
        out.append(len(m.pivots))
        if d == 2:
            require(ordinary(lists) == out[-1])
    return tuple(out)


def counts():
    missing2 = comb(21, 2)-2*comb(11, 2)
    missing3 = comb(22, 3)-4*comb(12, 3)-comb(6, 3)
    require(missing3 == 64*10)
    # Necessary counts from total restrictions and the common quadric.
    def lower(d, minimum_four):
        return min(k+l for k in range(13) for l in range(minimum_four, 13)
                   if k*comb(9+d, d)+l*comb(3+d, d) >= comb(19+d, d))
    return missing2, missing3, lower(2, 1), lower(3, 5)


def reductions():
    changes = {1: -4, 10: 7, 12: -7, 21: 4, 22: -3}
    coeffs = tuple(sum(c*comb(i, j) for i, c in changes.items()) for j in range(5))
    require(coeffs == (-3, 0, 0, 0, 0))
    start = 5+64+20*(5-1)+1+105-100
    return start, start+50*coeffs[0], coeffs


if __name__ == "__main__":
    require(all((n % 8+n//8) % 8+(n % 8+n//8)//8 <= 7 for n in range(50)))
    require(counts() == (100, 640, 5, 12))
    require(reductions()[:2] == (155, 5))
    print("Missing quadrics, missing cubics, two lower bounds:", counts())
    for d, seven, expected in [(2, False, (55, 95, 100)),
                               (3, False, (220, 440, 460)),
                               (3, True, (220, 440, 656, 872, 1080))]:
        result = ranks(d, seven)
        require(result == expected)
        print("Degree", d, "on", 2+len(result), "branches, mixed ranks:", result)
    print("Remaining cubic multiples:", len(mixed(3))-result[-1])
    print("Initial rank, final rank and change through degree four:", reductions())
