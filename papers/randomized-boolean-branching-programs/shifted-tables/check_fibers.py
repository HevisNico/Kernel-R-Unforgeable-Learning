"""Exact checks for Rare zeros over every finite field.

Run with Python 3.10+ and assertions on. The computations exercise the
individual proof steps, including examples below the sufficient field size.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, prod

from check_moments import field_tables


def evaluate(poly, x, q):
    value = 0
    for c in reversed(poly):
        value = (value*x+c) % q
    return value


def derivative(poly, x, q):
    return evaluate([i*c for i, c in enumerate(poly)][1:], x, q)


def interpolate(values, q):
    """Use Lagrange interpolation at 0,...,len(values)-1 over a prime field."""
    size = len(values)
    row = [0]*size
    for i, y in enumerate(values):
        denom, poly = 1, [1]
        for j in range(size):
            if j != i:
                denom = denom*(i-j) % q
                poly = [(a-j*b) % q for a, b in zip([0]+poly, poly+[0])]
        scale = y*pow(denom, -1, q)
        row = [(a+scale*b) % q for a, b in zip(row, poly)]
    return row


def determinant(rows, q):
    m = len(rows)
    result = 0
    for p in permutations(range(m)):
        signs = sum(x > y for x, y in combinations(p, 2))
        result += (-1)**signs * prod(rows[i][j] for i, j in enumerate(p))
    return result % q


def fiber(lines, u, q):
    # A summand is the indicator of (u,pu+b,ru+c) times a linear weight.
    values = Counter()
    for p, b, r, c, a, e in lines:
        values[(p*u+b) % q, (r*u+c) % q] += (a*u+e) % q
    return [(y, z, w % q) for (y, z), w in values.items() if w % q]


def moments(points, r, q):
    # Interpolate y**r and z using the node y.
    def moment(i, j=0):
        return sum(w*pow(y, i, q)*z**j for y, z, w in points) % q

    mat = [[moment(i+j) for j in range(r)] for i in range(r)]
    data = [determinant(mat, q)]
    for rhs in ([moment(i+r) for i in range(r)], [moment(i, 1) for i in range(r)]):
        for j in range(r):
            replaced = [row[:j]+[v]+row[j+1:] for row, v in zip(mat, rhs)]
            data.append(determinant(replaced, q))
    return data


LINES = [(0, 0, 1, 0, 0, 1), (1, 0, 2, 0, 0, 2), (3, 4, 2, 5, 1, 2)]


def check_equations():
    # The second case satisfies the theorem's explicit large-field threshold.
    # Here q=65537, h=1, A=2, a=1. Exhaust every fiber.
    regular = irregular = colliding = 0
    for q, lines in ((43, LINES), (65537, [(0, 0, 1, 0, 0, 1), (1, 2, 1, 3, 1, 7)])):
        r = len(lines)
        D = r*(1+r)
        if q > 43:
            assert q >= 512*r**5*2
        table = [moments(fiber(lines, u, q), r, q) for u in range(D+1)]
        polys = [interpolate(values, q) for values in zip(*table)]
        bounds = [D-r]+[D-j for j in range(r)]+[D-r+1-j for j in range(r)]
        assert all(not any(poly[bound+1:]) for poly, bound in zip(polys, bounds))
        for u in range(q):
            points = fiber(lines, u, q)
            vals = [evaluate(p, u, q) for p in polys]
            assert vals == moments(points, r, q)
            delta, roots, coord = vals[0], vals[1:r+1], vals[r+1:]
            assert bool(delta) == (len(points) == r and len({y for y, _, _ in points}) == r)
            colliding += len({y for y, _, _ in points}) < len(points)
            slopes = {((p*u+b) % q, (s*u+c) % q): (p, s)
                      for p, b, s, c, _, _ in lines}
            for y, z, _ in points:
                assert (delta*y**r-evaluate(roots, y, q)) % q == 0
                assert (delta*z-evaluate(coord, y, q)) % q == 0
                if not delta:
                    irregular += 1
                    continue
                # Check both first derivatives and the two vertical pivots.
                dvals = [derivative(p, u, q) for p in polys]
                dy, dz = slopes[y, z]
                pivot = (delta*r*y**(r-1)-derivative(roots, y, q)) % q
                assert pivot != 0
                assert (dvals[0]*y**r-evaluate(dvals[1:r+1], y, q)+dy*pivot) % q == 0
                assert (dvals[0]*z-evaluate(dvals[r+1:], y, q)
                        -dy*derivative(coord, y, q)+delta*dz) % q == 0
                regular += 1
    assert colliding and irregular
    print(f"Equations: {regular} regular points, {irregular} irregular points, "
          f"{colliding} fibers with node collisions")


def check_minors():
    q = 43
    fibers = [fiber(LINES, u, q) for u in range(q)]
    cases = 0
    for u, points in enumerate(fibers):
        k = len(points)
        for j in range(1, k+1):
            for marked in combinations(range(k), j):
                # Separate the entire small fiber here to simplify the product W.
                scalar = next(s for s in range(q) if
                              len({(y+s*z) % q for y, z, _ in points}) == k)
                kill = [y+scalar*z for i, (y, z, _) in enumerate(points) if i not in marked]
                determinants = []
                for row in fibers:
                    nodes = [(y+scalar*z, w) for y, z, w in row]
                    weighted = [(b, w*prod(b-c for c in kill)) for b, w in nodes]
                    moments = [sum(w*b**i for b, w in weighted) % q for i in range(2*j-1)]
                    value = determinant([moments[i:i+j] for i in range(j)], q)
                    assert not value or len(row) >= j
                    determinants.append(value)
                assert determinants[u]
                bound = j*k  # a=1
                poly = interpolate(determinants[:bound+1], q)
                assert all(evaluate(poly, v, q) == z for v, z in enumerate(determinants))
                assert sum(map(len, fibers)) >= j*(q-bound)
                cases += 1
    print(f"Weighted minors: {cases} marked subsets, all {q} fibers per determinant")


def check_projection():
    # Exhaust surjections from three coordinates to one. Check E N and E NZ
    # separately, including the ordered diagonal pairs in the second count.
    q = 11
    vectors = [v for v in product(range(q), repeat=3) if any(v)]
    points = [(u, y, z) for u in range(q) for y, z, _ in fiber(LINES, u, q)]
    m = Fraction(len(points), q)
    D = len(LINES)*(1+len(LINES))
    rho = Fraction(q**2-1, q**3-1)
    rho2 = rho*Fraction(q**2-q, q**3-q)
    tests = 0
    for x in points:
        u, y, z = x
        if moments(fiber(LINES, u, q), len(LINES), q)[0] == 0:
            continue
        p, r = next((p, r) for p, b, r, c, _, _ in LINES
                    if (p*u+b-y) % q == (r*u+c-z) % q == 0)
        differences = [(a-u, b-y, c-z) for a, b, c in points if (a, b, c) != x]
        off = [(i, j, k) for i, j, k in differences if (j-p*i) % q or (k-r*i) % q]
        pairs = len(off)*len(differences)
        aligned = sum((i*b-j*a) % q == (i*c-k*a) % q == (j*c-k*b) % q == 0
                      for i, j, k in off for a, b, c in differences)
        assert aligned <= len(off)*D
        first = second = 0
        for a, b, c in vectors:
            N = sum((i*a+j*b+k*c) % q == 0 for i, j, k in off)
            Z = sum((i*a+j*b+k*c) % q == 0 for i, j, k in differences)
            first += N
            second += N*Z
            tests += 1
        assert Fraction(first, len(vectors)) == rho*len(off)
        assert Fraction(second, len(vectors)) == aligned*rho+(pairs-aligned)*rho2
        assert Fraction(second, len(vectors)) <= m*D+m*m
    assert tests
    print(f"Second projection: {tests} regular point and surjection pairs")

def check_small_fields():
    # Ternary distance and the leading exponent product, all functions on two symbols.
    q = 3
    plane = list(product(range(q), repeat=2))
    basis = [[(1-i*i) % q, (2*i) % q, (-1) % q] for i in range(q)]
    transform = [[basis[x][a]*basis[y][b] % q for x, y in plane] for a, b in plane]
    tested = 0
    for values in product(range(q), repeat=9):
        if not any(values):
            continue
        terms = [p for p, row in zip(plane, transform)
                 if sum(c*v for c, v in zip(row, values)) % q]
        wt = sum(v != 0 for v in values)
        i, j = max(terms)
        assert wt >= (q-i)*(q-j)
        d, e = divmod(max(map(sum, terms)), q-1)
        assert q*wt >= (q-e)*q**(2-d)
        tested += 1

    # Weighted pairs in the support of a hyperplane on four ternary symbols.
    # For x and its two neighbors y,z on a line, x=2y+2z in GF(3).
    points = [p+(0,) for p in product(range(3), repeat=3)]
    maps = list(product(range(3), repeat=4))
    dependencies = 0
    for x in points:
        covered = set()
        for y, z in combinations((y for y in points if y != x), 2):
            if any((a-2*b-2*c) % 3 for a, b, c in zip(x, y, z)):
                continue
            hits = {row for row in maps if all(
                sum(w*(a-b) for w, a, b in zip(row, x, other)) % 3 == 0
                for other in (y, z))}
            assert 3*len(hits) == len(maps)
            covered.update(hits)
            dependencies += 1
        assert len(covered) == len(maps)

    add, mul = field_tables(4)
    lines = []
    for a, b in [(1, b) for b in range(4)]+[(0, 1)]:
        for c in range(4):
            lines.append({(x, y) for x, y in product(range(4), repeat=2)
                          if add[mul[a][x]][mul[b][y]] == c})
    cancellations = 0
    for left, right in combinations(lines, 2):
        support = {z for z in product(range(4), repeat=2)
                   if add[int(z in left)][int(z in right)]}
        assert support == left ^ right and len(support) in (6, 8)
        cancellations += len(left & right)
    assert cancellations
    print(f"Small fields: {tested} nonzero ternary functions, "
          f"{dependencies} weighted pairs, {cancellations} GF(4) cancellations")


def check_inner():
    q, k, B = 3, 2, 48
    # Inner tolerance 1/3. All affine right hand sides are tested.
    points = list(product(range(q), repeat=k))
    equations = [(a, b, c) for a, b in points if a or b for c in range(q)]
    points_hit = [[int((a*x+b*y-c) % q == 0) for a, b, c in equations] for x, y in points]
    counts = [0]*len(equations)

    def bad_completions(rows, hits):
        return sum(comb(rows, t)*(q-1)**(rows-t)
                   for t in range(max(0, 2*B//3+1-hits), rows+1))

    prev = len(equations)*bad_completions(B, 0)
    assert prev < q**B
    for rows in reversed(range(B)):
        weights = [bad_completions(rows, h) for h in range(B+1)]
        def loss(hit):
            return sum(weights[v+w] for v, w in zip(counts, hit))
        update = min(points_hit, key=loss)
        assert q*loss(update) <= prev
        prev = loss(update)
        counts = [v+w for v, w in zip(counts, update)]
    assert prev == 0 and max(counts) <= 2*B//3
    print(f"Inner list: {B} greedy choices, highest affine count {max(counts)}/{B}")


if __name__ == "__main__":
    check_minors()
    check_equations()
    check_projection()
    check_small_fields()
    check_inner()
