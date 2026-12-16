"""Exact finite checks for What survives a reset with a hidden anchor?"""

from collections import Counter
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd, prod
from operator import xor

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")

SIGNS = {2: (1, -1), 3: (1, 1, 1), 4: (1, 1, -1, -1)}


def colorings(n, edges):
    """Enumerate from the edge list alone. Use a fixed connected ordering."""
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    order = []
    left = set(range(n))
    while left:
        v = max(left, key=lambda a: (len(adj[a] - left), len(adj[a]), -a))
        order.append(v)
        left.remove(v)
    x = [-1] * n

    def visit(t):
        if t == n:
            yield tuple(x)
            return
        i = order[t]
        banned = {x[j] for j in adj[i]}
        for a in range(3):
            if a not in banned:
                x[i] = a
                yield from visit(t + 1)
        x[i] = -1

    yield from visit(0)


def gram(rows):
    # Return the integer numerator matrix and one common denominator.
    cols = list(zip(*rows))
    m = len(rows)
    return tuple(tuple(3 * sum(x == y for x, y in zip(a, b)) - m
                       for b in cols) for a in cols), 2 * m


def numerator(g, t):
    return sum(map(prod, zip(*(g[i] for i in t))))


def entry(g, den, *t):
    return Q(numerator(g, t), len(g) * den ** len(t))


def rank(rows):
    pivots = {}
    for row in rows:
        a = list(map(Q, row))
        for i in range(len(a)):
            if not a[i]:
                continue
            if i not in pivots:
                pivots[i] = [x / a[i] for x in a]
                break
            c = a[i]
            a = [x - c * y for x, y in zip(a, pivots[i])]
    return len(pivots)


def diamond():
    n = 4
    edges = set(combinations(range(n), 2)) - {(2, 3)}
    rows = list(colorings(n, edges))
    g, den = gram(rows)
    assert len(rows) == 6 and g[2] == g[3] and rank(g) == 2
    for r, signs in SIGNS.items():
        # Condition actual independent colorings on the hidden relation.
        kept = []
        for a in range(n):
            conditional = [z for z in product(rows, repeat=r)
                           if sum(s * x[a] for s, x in zip(signs, z)) % 3 == 0]
            assert len(conditional) == 6 ** r // 3
            for i in range(r):
                short = Counter(z[:i] + z[i+1:] for z in conditional)
                assert len(short) == 6 ** (r - 1) and set(short.values()) == {2}
            kept.extend(conditional)

        for t in product(range(n), repeat=r):
            law = Counter(tuple(x[i] for i, x in zip(t, z)) for z in kept)
            v = entry(g, den, *t)
            for b in product(range(3), repeat=r):
                zero = sum(s * a for s, a in zip(signs, b)) % 3 == 0
                expected = (1 + (2 if zero else -1) * v) / 3 ** r
                assert Q(law[b], len(kept)) == expected
        print(f"Diamond r={r}: {len(kept)} anchor and coloring tuples,"
              f" {n**r} ordered queries, {3**r} outcomes each")
    for t in [(2, 2, 2), (3, 2, 2), (0, 2, 2)]:
        print(f"  {''.join('ABCD'[i] for i in t)}: T={entry(g, den, *t)},"
              f" zero sum={(1 + 2 * entry(g, den, *t)) / 3}")


def small_graphs():
    totals = Counter()
    seen = {}
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            totals['graphs'] += 1
            es = [e for k, e in enumerate(pairs) if mask >> k & 1]
            rows = list(colorings(n, es))
            if not rows:
                continue
            totals['colorable'] += 1
            totals['rows'] += len(rows)
            g, den = gram(rows)
            r = rank(g)
            totals['singular'] += r < n
            flat = [[entry(g, den, i, j, k) for j in range(n) for k in range(n)]
                    for i in range(n)]
            assert rank(flat) == r
            key = tuple(map(tuple, flat))
            value = tuple(tuple(Q(x, den) for x in row) for row in g)
            assert seen.setdefault(key, value) == value
            for i, j in pairs:
                totals['pairs'] += 1
                p = Q(sum(x[i] != x[j] for x in rows), len(rows))
                assert value[i][j] == 1 - 3 * p / 2
                d = [x - y for x, y in zip(value[i], value[j])]
                sq = sum(x*x for x in d)
                profile = [flat[i][k*n+k] - flat[j][k*n+k] for k in range(n)]
                assert (max(map(abs, profile)) == 0) == (p == 0)
                assert sum(x*y for x, y in zip(d, profile)) >= sq**2 / (3*r*n)
                assert max(map(abs, profile))**2 >= sq**3 / (9*r*r*n**3)
                for tail in [(), (i, i)]:
                    a = entry(g, den, i, i, *tail) + entry(g, den, j, j, *tail)
                    gap = a - 2*entry(g, den, i, j, *tail)
                    assert gap >= (1 - value[i][j])**2 / n
                    assert (gap == 0) == (p == 0)
    print("All labeled simple graphs on 1 to 5 vertices")
    print("  " + ", ".join(f"{k}={v}" for k, v in totals.items()))
    print(f"  cubic tensors={len(seen)}, distinct Gram matrices={len(set(seen.values()))}")


def hard_graph(m):
    base = set()
    for i in range(0, 3*m, 3):
        base.update(combinations(range(i, i + 3), 2))
        if i:
            base.update({(i-2, i), (i-1, i)})
    vertices = list(product(range(3*m), range(3), range(2)))
    es = {(i, j) for i, j in combinations(range(len(vertices)), 2)
          if (vertices[i][0], vertices[j][0]) in base
          and vertices[i][1] != vertices[j][1]}
    assert max(Counter(v for e in es for v in e).values()) <= 16
    swap = list(range(len(vertices)))
    swap[1], swap[3] = 3, 1
    other = {tuple(sorted((swap[x], swap[y]))) for x, y in es}
    return base, vertices, es, other


def family():
    for m in range(1, 6):
        base, vertices, es, other = hard_graph(m)
        n = len(vertices)
        common = list(colorings(3*m, base))
        assert len(common) == 3 * 2**m
        frequent = {tuple(x[a] for a, b, t in vertices) for x in common}
        rare = {tuple(x[b] for a, b, t in vertices)
                for x in colorings(3, combinations(range(3), 2))}
        x0, x1 = [set(colorings(n, e)) for e in (es, other)]
        assert x0 == frequent | rare
        assert x1 == {x[:1] + x[3:4] + x[2:3] + x[1:2] + x[4:] for x in x0}
        assert x0 & x1 == frequent
        assert all(x.count(0) == x.count(1) == x.count(2) for x in x0 | x1)
        p = Q(1, 1 + 2 ** (m-1))
        assert all(x[0] == x[1] for x in x0)
        assert Q(sum(x[0] != x[1] for x in x1), len(x1)) == p
        g0, den = gram(x0)
        g1, den1 = gram(x1)
        assert den == den1
        gaps = []
        for g in [g0, g1]:
            e = lambda *t: entry(g, den, *t)
            gaps.append((e(0, 0) - e(0, 1), e(0, 0, 0) - e(1, 0, 0),
                         e(0, 0, 0, 0) + e(1, 1, 0, 0) - 2*e(0, 1, 0, 0)))
        assert gaps[0] == (0, 0, 0)
        assert gaps[1] == (3*p*p/4, 3*p**3/8,
                           p*p*(3*(1-p)**2/4 + 15*p*p/16))
        print(f"  m={m}, n={n}, colorings per graph={len(x0)}, p={p},"
              " contrasts=" + ", ".join(map(str, gaps[1])))

        for r in SIGNS:
            if m > {2: 5, 3: 3, 4: 2}[r]:
                continue
            lim = n * den ** r
            total, largest = 0, 0
            for t in combinations_with_replacement(range(n), r):
                u, v = numerator(g0, t), numerator(g1, t)
                if r == 2:
                    assert 4 * min(u, v) >= -lim and 2 * max(u, v) <= lim
                else:
                    assert 12 * max(abs(u), abs(v)) <= 5 * lim
                largest = max(largest, abs(u - v))
                total += 1
            delta = Q(largest, lim)
            assert delta <= {2: 2 * p**2, 3: 2 * p**3, 4: 14 * p**2}[r]
            print(f"    r={r}, unordered queries with repetition={total},"
                  f" maximum change={delta}")


def psd(matrix):
    """Integer Schur complements, normalizing each to keep numbers small."""
    a = [list(row) for row in matrix]
    while a:
        pivot, row = a[0][0], a[0][1:]
        if pivot < 0 or (not pivot and any(row)):
            return False
        rest = [r[1:] for r in a[1:]]
        if pivot:
            rest = [[pivot * v - x * y for v, y in zip(r, row)]
                    for r, x in zip(rest, row)]
            scale = gcd(*(x for r in rest for x in r)) or 1
            rest = [[x // scale for x in r] for r in rest]
        a = rest
    return True


def masks(n, k):
    return [sum(1 << i for i in u) for u in combinations(range(n), k)]


def sign(a, x):
    return 1 - 2 * ((x & a).bit_count() % 2)


def moment_matrix(n, moments):
    labels = [0] + masks(n, 1) + masks(n, 2)
    return [[moments[a ^ b] for a in labels] for b in labels]


def four_cells(m):
    # All-minus inclusive counts on subsets of four columns.
    high = masks(4, 3) + [15]
    tables = {}
    for trial in product(range(3), repeat=len(high)):
        inc = {x: (m, 4, 2)[x.bit_count()] for x in range(16)
               if x.bit_count() <= 2}
        inc.update(zip(high, trial))
        counts = [sum((-1)**((u ^ x).bit_count()) * c for u, c in inc.items()
                      if (u & x) == x) for x in range(16)]
        if min(counts) < 0:
            continue
        counts[0] -= m - 8
        assert min(counts) >= 0 and sum(counts) == 8
        mu = [sum(c * sign(s, x) for x, c in enumerate(counts)) for s in high]
        assert mu == [8 * (1 - t) for t in trial[:4]] + [
            8 * (3 - sum(trial[:4]) + 2 * trial[4])]
        assert sorted(map(abs, mu)) == [0, 0, 0, 0, 8]
        tables[tuple(mu)] = counts
    assert len(tables) == 10
    return tables


def five_columns(options):
    # Glue the five four-position tables on their common triple moments.
    scopes = masks(5, 4)
    triples = masks(5, 3)
    keys = triples + scopes
    accepted = {8: set(), 9: set()}
    tested = 0

    def visit(i, mu):
        nonlocal tested
        if i < len(scopes):
            scope = scopes[i]
            positions = [t for t in triples if (scope & t) == t] + [scope]
            for t in options:
                new = dict(zip(positions, t))
                if all(mu.get(s, val) == val for s, val in new.items()):
                    visit(i + 1, {**mu, **new})
            return
        tested += 1
        for m in (8, 9):
            original = {s: val + m - 8 for s, val in mu.items()}
            if psd(moment_matrix(5, original)):
                accepted[m].add(tuple(mu[s] for s in keys))

    visit(0, {s: 8 if s == 0 else 0 for s in range(32) if s.bit_count() <= 2})
    # Independently generate all choices of five distinct nonconstant
    # characters of the three-bit cube, with arbitrary sign orientations.
    realizable = set()
    for labels in permutations(range(1, 8), 5):
        supports = [s for s in keys if reduce(
            xor, (v for i, v in enumerate(labels) if (s >> i) & 1)) == 0]
        for flip in range(32):
            realizable.add(tuple(8 * sign(s, flip) if s in supports else 0
                                 for s in keys))
    assert accepted[8] == accepted[9] == realizable
    print(f"  five columns: {tested} consistent families per mass,"
          f" {len(realizable)} pass PSD at each mass, exactly the cube families")


def appendix():
    print("Four-position tables before sampling")
    weights = [(-1, 3, 1, 1, 3)[x.bit_count()] for x in range(16)]
    mu = [sum(c * sign(s, x) for x, c in enumerate(weights)) for s in range(16)]
    k = moment_matrix(4, mu)
    assert mu[0] == 24 and psd(k) and rank(k) == 10
    assert all((h*h - 5*h + 5)**2 == 1 + 24*(h == 0) for h in range(5))
    print("  signed example: mass=24, minimum entry=-1, PSD rank=10")
    tables = four_cells(8)
    assert tables == four_cells(9)
    assert rank(moment_matrix(3, [8] + [0]*7)) == 7
    print("  four columns: 10 tables at each mass, identical after subtraction")
    five_columns(tables)


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)]
            for row in a]


def gram_inverse_on_range(g):
    """L G v = v on the range, using independent columns and exact arithmetic."""
    idx = []
    for j in range(len(g)):
        if rank([g[i] for i in idx + [j]]) > len(idx):
            idx.append(j)
    cols = [[Q(row[i]) for i in idx] for row in g]
    # If v=Cx, restricting Gv to idx gives C^T Cx.
    a = mm(list(zip(*cols)), cols)
    extract = [[Q(i == j) for j in range(len(g))] for i in idx]
    aug = [r + s for r, s in zip(a, extract)]
    for i in range(len(idx)):
        aug[i] = [x/aug[i][i] for x in aug[i]]
        for j in range(len(idx)):
            if j != i:
                aug[j] = [x-aug[j][i]*y for x, y in zip(aug[j], aug[i])]
    left = mm(cols, [row[len(idx):] for row in aug])
    assert mm(left, mm(g, g)) == g
    return left


def read_law(rows, i, b, separate):
    """Count outputs directly, eliminating leaves by convolution over F_3."""
    n, m = len(rows[0]), len(rows)
    r = len(b)
    # For each hidden list and each last row, count the leaf answers and
    # their signed anchor sum. Condition on the required value of that sum.
    anchors = (product(range(n), repeat=r-1) if separate
               else [(a,)*(r-1) for a in range(n)])
    out = Counter()
    for a in anchors:
        leaf = {((), 0): 1}
        for j, v in enumerate(a):
            local = Counter((x[i[j]], b[j]*x[v] % 3) for x in rows)
            tmp = Counter()
            for (prev, z), ways in leaf.items():
                for (y, t), count in local.items():
                    tmp[prev + (y,), (z+t) % 3] += ways*count
            leaf = tmp
        for x in rows:
            required = sum(s*x[v] for s, v in zip(b, a)) % 3
            for (prev, z), ways in leaf.items():
                if z == required:
                    out[prev + (x[i[-1]],)] += ways
    total = sum(out.values())
    assert total * 3 == m**r * n**(r-1 if separate else 1)
    return {y: Q(c, total) for y, c in out.items()}


def residue(i, b):
    return sum(x*y for x, y in zip(i, b)) % 3


def character(y, b):
    return Q(1) if residue(y, b) == 0 else Q(-1, 2)


def recover(rows, b):
    r, n = len(b), len(rows[0])
    g, den = gram(rows)
    g = [[Q(x, den) for x in row] for row in g]
    left = gram_inverse_on_range(g)
    lists = list(product(range(n), repeat=r))
    moments = {}
    for i in lists:
        law = read_law(rows, i, b, True)
        moments[i] = sum(v*character(y, b) for y, v in law.items())
        for y in product(range(3), repeat=r):
            assert law.get(y, 0) == (1 + 2*moments[i]*character(y, b))/3**r
    for axis in range(r-1):
        moments = {i: n*sum(left[i[axis]][j]*moments[i[:axis]+(j,)+i[axis+1:]]
                            for j in range(n)) for i in lists}
    for i in lists:
        target = sum(character(tuple(x[t] for t in i), b) for x in rows)/len(rows)
        assert moments[i] == target
    return len(lists)


def hidden_addresses():
    print("Limits of a common anchor and separate hidden addresses")
    full = list(product(range(3), repeat=3))
    plane = [x for x in full if sum(x) % 3 == 0]
    diamond_rows = list(colorings(4, set(combinations(range(4), 2)) - {(2, 3)}))
    for r, b in SIGNS.items():
        total = 0
        for i in product(range(3), repeat=r):
            assert read_law(full, i, b, False) == read_law(plane, i, b, False)
            total += 1
        print(f"  common anchor, r={r}: {total} identical answer laws")
    for rows in [full, plane]:
        law = read_law(rows, (0, 1, 2), (1, 1, 1), True)
        zero = sum(p for y, p in law.items() if sum(y) % 3 == 0)
        assert zero == (Q(1, 3) if rows == full else Q(11, 27))
        print(f"  separate addresses: rows={len(rows)}, zero sum={zero}")
    for name, rows in [("all triples", full), ("plane", plane),
                       ("diamond", diamond_rows)]:
        total = sum(recover(rows, b) for b in SIGNS.values())
        print(f"  {name}: {total} recovered character means")


if __name__ == "__main__":
    diamond()
    small_graphs()
    print("Two graphs from each chain of triangles")
    family()
    appendix()
    hidden_addresses()
