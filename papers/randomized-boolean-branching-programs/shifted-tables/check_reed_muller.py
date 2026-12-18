"""Finite tests for Low-weight Reed--Muller words over every finite field.

Python 3.10+, standard library. The recovery demonstration uses the
candidate search of the paper on small, explicitly listed supports.
The other tests use interpolation or duality independently of that search.
"""

from itertools import combinations, combinations_with_replacement, product


class Field:
    """Small prime fields and three extension fields, low digit first."""

    def __init__(self, q):
        p, e, relation = {
            4: (2, 2, (1, 1)),      # X^2 = X+1
            8: (2, 3, (1, 1, 0)),   # X^3 = X+1
            9: (3, 2, (2, 0)),      # X^2 = -1
        }.get(q, (q, 1, (0,)))
        assert q == p**e
        self.q, self.p, self.e = q, p, e
        self.el = range(q)
        self.digits = [tuple(a//p**i % p for i in range(e)) for a in self.el]

        def number(ds):
            return sum(d % p * p**j for j, d in enumerate(ds))

        def times(a, b):
            out = [0]*(2*e-1)
            for i, u in enumerate(a):
                for j, v in enumerate(b):
                    out[i+j] += u*v
            for i in reversed(range(e, len(out))):
                for j, c in enumerate(relation):
                    out[i-e+j] += out[i]*c
            return number(out[:e])

        self.add = [[number(x+y for x, y in zip(a, b)) for b in self.digits]
                    for a in self.digits]
        self.neg = [row.index(0) for row in self.add]
        self.mul = [[times(a, b) for b in self.digits] for a in self.digits]
        self.inv = [0] + [row.index(1) for row in self.mul[1:]]
        self.pow = [[1] for _ in self.el]
        for x in self.el:
            for _ in range(q-1):
                self.pow[x].append(self.mul[x][self.pow[x][-1]])
            assert self.pow[x][-1] == int(x != 0)

    def dot(self, a, b):
        value = 0
        for x, y in zip(a, b):
            value = self.add[value][self.mul[x][y]]
        return value

    def axpy(self, u, a, v):
        row = self.mul[a]
        return tuple(self.add[x][row[y]] for x, y in zip(u, v))

    def monomial(self, x, exponents):
        y = 1
        for a, b in zip(x, exponents):
            y = self.mul[y][self.pow[a][b]]
        return y

    def basis(self, rows):
        pivots = {}
        for row in rows:
            v = tuple(row)
            for i, u in pivots.items():
                if v[i]:
                    v = self.axpy(v, self.neg[v[i]], u)
            if any(v):
                j = next(i for i, x in enumerate(v) if x)
                pivots[j] = tuple(self.mul[self.inv[v[j]]][x] for x in v)
        return list(pivots.values())

    def coordinates(self, rows):
        """Map each vector in the span to its unique basis coefficients."""
        rows = list(rows)
        table = {tuple(0 for _ in rows[0]): ()}
        for v in rows:
            table = {self.axpy(x, a, v): z+(a,)
                     for x, z in table.items() for a in self.el}
        assert len(table) == self.q**len(rows)
        return table

    def flat(self, points):
        x, *rest = points
        dirs = self.basis(self.axpy(y, self.neg[1], x) for y in rest)
        if not dirs:
            return {x: ()}
        return {self.axpy(x, 1, y): z for y, z in self.coordinates(dirs).items()}


def additive_spaces(f):
    """Enumerate all reduced echelon bases over the prime field."""
    base = Field(f.p)
    n = 2*f.e
    encode = lambda a: sum(x*f.p**i for i, x in enumerate(a))
    for k in range(n+1):
        for piv in combinations(range(n), k):
            free = [(i, j) for i in range(k) for j in range(piv[i]+1, n)
                    if j not in piv]
            for data in product(base.el, repeat=len(free)):
                rows = [[int(j == v) for j in range(n)] for v in piv]
                for (i, j), a in zip(free, data):
                    rows[i][j] = a
                pts = base.coordinates(rows) if rows else [(0,)*n]
                yield k, [(encode(x[:f.e]), encode(x[f.e:])) for x in pts]


def check_additive(q, expected):
    f = Field(q)
    # Coefficients of 1-(X-a)^(q-1), computed by repeated multiplication.
    deltas = []
    for a in f.el:
        poly = (1,)
        for _ in range(q-1):
            poly = f.axpy((0,)+poly, f.neg[a], poly+(0,))
        deltas.append(f.axpy([1]+[0]*(q-1), f.neg[1], poly))
    assert all(f.dot(deltas[x], f.pow[y]) == (x == y) for x, y in product(f.el, repeat=2))
    orders = list(product(f.el, repeat=2))
    data = {(x, y): [f.mul[deltas[x][i]][deltas[y][j]] for i, j in orders]
            for x, y in orders}
    count = 0
    for k, points in additive_spaces(f):
        basis = f.basis(points)
        if basis:
            coords = f.coordinates(basis)
            first = len({coords[x][0] for x in points})
        else:
            first = 1
        second = f.p**k // first
        bound = 2*q - first - second
        high = [i for i, pair in enumerate(orders) if sum(pair) >= bound]
        # The degree is invariant under the basis change. Test in raw coordinates.
        assert len(f.basis([data[x][i] for i in high] for x in points)) == len(points)
        count += 1
    assert count == expected
    print("Additive spaces over F_%d:" % q, count)


def all_supported_dimension(f, points, degree):
    # The dual order is (q-1)n-degree-1. Compare dimensions on a fixed union.
    n = len(points[0])
    tests = [a for a in product(f.el, repeat=n) if sum(a) < (f.q-1)*n-degree]
    return len(points) - len(f.basis([f.monomial(x, a) for x in points] for a in tests))


def words_on_flat(f, flat, h, a=0):
    u = len(next(iter(flat.values())))
    for exponent in product(f.el, repeat=u):
        if sum(exponent) <= (f.q-1)*(u-h)+a:
            yield {x: f.monomial(z, exponent) for x, z in flat.items()}


def solve_columns(f, columns, target, points):
    """Return coordinates in possibly dependent columns, or None."""
    pivots = {}
    zero = (0,)*len(columns)
    for i, col in enumerate(columns):
        row = tuple(col.get(x, 0) for x in points)
        witness = zero[:i]+(1,)+zero[i+1:]
        for j, (v, coeffs) in pivots.items():
            a = f.neg[row[j]]
            if a:
                row = f.axpy(row, a, v)
                witness = f.axpy(witness, a, coeffs)
        if any(row):
            j = next(j for j, v in enumerate(row) if v)
            scale = f.mul[f.inv[row[j]]]
            pivots[j] = tuple(scale[x] for x in row), tuple(scale[x] for x in witness)
    goal = tuple(target.get(x, 0) for x in points)
    answer = zero
    for j, (v, coeffs) in pivots.items():
        a = goal[j]
        goal = f.axpy(goal, f.neg[a], v)
        answer = f.axpy(answer, a, coeffs)
    return None if any(goal) else answer


def check_splitting():
    # Entire vector spaces of words on pairs of intersecting planes.
    for q, h, a in [(2, 1, 0), (3, 1, 0), (3, 1, 1), (3, 2, 0), (4, 1, 0)]:
        f = Field(q)
        origin = (0,)*4
        units = [tuple(int(i == j) for i in range(4)) for j in range(4)]
        flats = [f.flat([origin]+units[i:i+2]) for i in [0, 2]]
        union = sorted(set().union(*flats))
        local = [w for v in flats for w in words_on_flat(f, v, h, a)]
        rank = len(f.basis([w.get(x, 0) for x in union] for w in local))
        global_dim = all_supported_dimension(f, union, (4-h)*(q-1)+a)
        assert rank == global_dim
        print("Two planes q=%d h=%d a=%d: local and global dimension" % (q, h, a), rank)
    f = Field(5)
    lines = [{(a*x, b*x) for x in f.el} for a, b in [(1, 0), (0, 1), (1, 1)]]
    union = sorted(set().union(*lines))
    dim = all_supported_dimension(f, union, 4)
    assert dim == 4 and len(f.basis([int(x in v) for x in union] for v in lines)) == 3
    print("Three concurrent lines over F_5: indicator rank 3, global dimension", dim)


def candidate_flats(f, support, h, budget, top):
    # Enumerate restrictions of all affine functionals using an augmented basis.
    pts = sorted(support)
    aug = [(1,)+x for x in pts]
    chart = f.coordinates(f.basis(aug))
    zero_sets = {frozenset(x for x, y in zip(pts, aug) if not f.dot(c, chart[y]))
                 for c in chart.values()}
    k = 0
    while f.q**k < 8*(budget+1)**2:
        k += 1
    intersections = {frozenset(pts)}
    for _ in range(k):
        intersections = {s & z for s in intersections for z in zero_sets}
    # The zero functional and constant one allow padding and empty erasures.
    out = {}
    for erase in combinations_with_replacement(intersections, budget-1):
        left = set(pts).difference(*erase)
        if not left:
            continue
        v = f.flat(sorted(left))
        dim = len(next(iter(v.values())))
        if h <= dim <= top:
            out[frozenset(v)] = v
    return list(out.values())


def recover(f, word, h, budget, a=0):
    """Small-instance recovery, returning affine charts and local polynomials.

    word is the dictionary of nonzero values, budget is floor(C).
    Each output pair contains a point-to-coordinate table for the flat
    and a dictionary from local exponent tuples to field coefficients.
    """
    if not word:
        return []
    pts = sorted(word)
    if h == 0:
        return [({x: ()}, {(): word[x]}) for x in pts]
    for top in range(h, len(pts[0])+1):
        flats = candidate_flats(f, pts, h, budget, top)
        for t in range(1, budget+1):
            for chosen in combinations(flats, t):
                union = set().union(*chosen)
                if not set(word) <= union:
                    continue
                labels, cols = [], []
                for i, chart in enumerate(chosen):
                    u = len(next(iter(chart.values())))
                    for exp in product(f.el, repeat=u):
                        if sum(exp) <= (f.q-1)*(u-h)+a:
                            labels.append((i, exp))
                            cols.append({x: f.monomial(z, exp) for x, z in chart.items()})
                data = solve_columns(f, cols, word, sorted(union))
                if data is not None:
                    polys = [{} for _ in chosen]
                    for (i, exp), c in zip(labels, data):
                        if c:
                            polys[i][exp] = c
                    return [(v, p) for v, p in zip(chosen, polys) if p]
    raise ValueError("No representation in the candidate list")


def verify_recovered(f, word, h, budget, a=0):
    parts = recover(f, word, h, budget, a)
    assert len(parts) <= budget
    rebuilt = {}
    dims = []
    for chart, poly in parts:
        u = len(next(iter(chart.values())))
        dims.append(u)
        assert max(map(sum, poly)) <= (f.q-1)*(u-h)+a
        for x, z in chart.items():
            y = f.dot(poly.values(), (f.monomial(z, exp) for exp in poly))
            rebuilt[x] = f.add[rebuilt.get(x, 0)][y]
    assert {x: y for x, y in rebuilt.items() if y} == word
    return max(dims)-h, len(parts)


def check_recovery():
    f = Field(3)
    for sign in [1, 2]:
        word = {}
        for x in product(f.el, repeat=4):
            value = f.add[int(not any(x[:2]))][sign if not any(x[2:]) else 0]
            if value:
                word[x] = value
        result = verify_recovered(f, word, 2, 2)
        assert len(word) == 18-sign and result == (0, 2)
        print("Recovery over F_3: weight", len(word), "excess and pieces", result)
    # Nonconstant local values in an extension field. The element encoded by 2
    # satisfies alpha^2 = alpha+1. Both terms take value alpha at the origin.
    f = Field(4)
    word = {}
    for x in product(f.el, repeat=4):
        left = f.add[2][x[0]] if not any(x[2:]) else 0
        right = f.add[2][x[2]] if not any(x[:2]) else 0
        value = f.add[left][right]
        if value:
            word[x] = value
    result = verify_recovered(f, word, 2, 2, a=1)
    assert len(word) == 22 and (0,)*4 not in word and result == (0, 2)
    print("Recovery over F_4: weight", len(word), "excess and pieces", result)
    f = Field(5)
    word = {(z, 0): f.inv[z] for z in range(1, 5)}
    word.update({(0, z): f.inv[z] for z in range(1, 5)})
    word.update({(z, z): f.neg[f.inv[z]] for z in range(1, 5)})
    result = verify_recovered(f, word, 1, 3)
    assert result == (1, 1)
    print("Recovery over F_5: weight", len(word), "excess and pieces", result)


def rank_jump(q, degree, n, expected):
    f = Field(q)
    xs = list(product(f.el, repeat=n))
    exps = [a for a in xs if sum(a) <= degree]
    generators = [tuple(f.monomial(x, a) for x in xs) for a in exps]
    best = len(xs)+1
    count = 0

    def visit(i, values):
        nonlocal best, count
        if i < len(generators):
            for c in f.el:
                visit(i+1, f.axpy(values, c, generators[i]))
            return
        count += 1
        weight = len(values) - values.count(0)
        if weight < best and len(f.basis((1,)+x for x, a in zip(xs, values) if a)) == n+1:
            best = weight

    visit(0, (0,)*len(xs))
    assert best == expected
    print("RM_%d(%d,%d):" % (q, degree, n), count, "words, first full affine rank", best)


if __name__ == "__main__":
    for size, number in [(4, 67), (8, 2825), (9, 212)]:
        check_additive(size, number)
    check_splitting()
    check_recovery()
    rank_jump(2, 2, 4, 6)
    rank_jump(3, 2, 3, 12)
    rank_jump(4, 3, 2, 6)
