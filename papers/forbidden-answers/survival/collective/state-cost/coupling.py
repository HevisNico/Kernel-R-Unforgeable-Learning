"""Checks for 'What changes when two resets share their bits?'

Run python3 -B coupling.py in the same directory as adjacency.py.
The graph search uses only edges and the three fixed palette colors.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, prod

from adjacency import Graph, colorings, edge, neighbors, put


def at_most_one(g, flags):
    seen = flags[0]
    for f in flags[1:]:
        g.implies(f, g.neg(seen))
        seen = g.either(seen, f)
    return seen


def iff(g, a, b):
    g.implies(a, b)
    g.implies(b, a)


def two_or_none(g, flags, enable):
    seen, two = flags[0], g.node(1, 2)
    for f in flags:
        g.implies(f, enable)
    for f in flags[1:]:
        g.implies(f, g.neg(two))
        two = g.either(two, g.both(seen, f))
        seen = g.either(seen, f)
    g.implies(enable, two)


def build(n):
    g = Graph()
    a, b, c, d, e = modes = [g.bit() for _ in range(5)]
    q = at_most_one(g, modes)
    p = g.node(1, 2)
    row, col = g.either(a, b), g.either(c, d)
    line = [g.bit() for _ in range(n)]
    iff(g, at_most_one(g, line), g.either(row, col))
    pair = [g.bit() for _ in range(n)]
    two_or_none(g, pair, g.either(b, d))
    cut = [g.node(1, 2)] + [g.bit() for _ in range(n - 1)]
    any_cut = cut[0]
    for z in cut[1:]:
        any_cut = g.either(any_cut, z)
    iff(g, e, any_cut)

    def array(read, left, check_zero, check_one):
        # A check for zero forbids a one, so it activates H_1.
        roots = [(g.image(f, 0, 2), g.node(1, 2)) for f in left]
        ends = [(g.image(o, 1, 2), g.image(z, 1, 2))
                for o, z in zip(check_one, check_zero, strict=True)]
        for i, u in enumerate(roots):
            for j, h in enumerate(ends):
                index = n * i + j if read == 0 else n * n + n * j + i
                g.cells.append(((read, i, j), index, u, h))

    array(0, [g.both(row, v) for v in line], [a] * n, [g.both(b, v) for v in pair])
    array(1, [g.either(g.both(col, v), s) for v, s in zip(line, cut)],
          [g.either(c, g.both(e, g.neg(s))) for s in cut], [g.both(d, v) for v in pair])
    assert edge(p, q) not in g.fixed
    return g, p, q


def bit(x, n, i, j):
    return (x >> (i * n + j)) & 1


def row_ok(x, n):
    return all(sum(bit(x, n, i, j) for j in range(n)) == 1 for i in range(n))


def col_ok(y, n):
    return all(sum(bit(y, n, i, j) for i in range(n)) == 1 for j in range(n))


def rooted(y, n):
    reach = {0}
    for _ in range(n):
        reach.update({j for i in reach for j in range(n) if bit(y, n, i, j)})
    return len(reach) == n


def single(x, n):
    if x.bit_count() != n:
        return False
    v, seen = 0, set()
    for _ in range(n):
        out = [j for j in range(n) if bit(x, n, v, j)]
        if len(out) != 1 or v in seen:
            return False
        seen.add(v)
        v = out[0]
    return v == 0


def failures(z, n, second):
    ans = 0
    for i in range(n):
        d = sum(bit(z, n, j, i) if second else bit(z, n, i, j) for j in range(n))
        ans += (d == 0) + comb(d, 2)
    if second:
        for s in range(2, 1 << n, 2):
            ans += not any(bit(z, n, i, j) for i, j in product(range(n), repeat=2)
                           if not (s >> i) & 1 and (s >> j) & 1)
    return ans


def graph_checks(n):
    g, p, q = build(n)
    m = n * n
    host = set(g.fixed)
    for _, _, u, h in g.cells:
        for v, w in product(u, h):
            put(host, v, w)
    assert len({pos for _, pos, _, _ in g.cells}) == 2 * m
    deg = None
    for z in [0, (1 << (2 * m)) - 1] + [1 << i for i in range(2 * m)]:
        graph = g.switches([(z >> i) & 1 for i in range(2 * m)])
        cur = list(map(len, neighbors(g.size, graph)))
        assert deg is None or deg == cur
        deg = cur

    # Filter every fixed-part coloring by its two possible matchings per cell.
    off = count = 0
    survivors = [0] * (1 << (2 * m))
    for f in colorings(g, g.fixed):
        count += 1
        options = [set(range(2)) for _ in range(2 * m)]
        for _, pos, (u, dummy), h in g.cells:
            for d in (0, 1):
                if f[u] == f[h[d]] or f[dummy] == f[h[1 - d]]:
                    options[pos].discard(d)
        if f[p] == f[q]:
            assert all(len(s) == 2 for s in options)
            off += 1
            continue
        masks = [0]
        for k, s in enumerate(options):
            masks = [z | (d << k) for z in masks for d in s]
        for z in masks:
            survivors[z] += 1
    assert off == 1 and count == 1 + 2 * n * (1 + comb(n, 2)) + 2 ** (n - 1) - 1
    left = [failures(z, n, False) for z in range(1 << m)]
    right = [failures(z, n, True) for z in range(1 << m)]
    for x, a in enumerate(left):
        assert (a == 0) == row_ok(x, n)
        assert (right[x] == 0) == (col_ok(x, n) and rooted(x, n))
        assert (a + right[x] == 0) == single(x, n)
        for y, b in enumerate(right):
            assert survivors[x | (y << m)] == a + b
    print(f"n={n}: {g.size} vertices, {count} fixed-part colorings,"
          f" {len(survivors)} pairs, {survivors.count(0)} forced, {factorial(n-1)} forced on diagonal.")


def det(matrix):
    n = len(matrix)
    total = 0
    for p in permutations(range(n)):
        inv = sum(p[i] > p[j] for i, j in combinations(range(n), 2))
        total += (-1)**inv * prod(matrix[i][j] for i, j in enumerate(p))
    return total


def exclusive(p):
    return [v * prod(1 - u for j, u in enumerate(p) if j != i) for i, v in enumerate(p)]


def factors(z, n):
    a = prod(sum(exclusive(z[i*n:(i+1)*n])) for i in range(n))
    rows = []
    for j in range(n):
        weights = exclusive(z[j::n])
        row = [-v if j else 0 for v in weights]
        row[j] += sum(weights)
        rows.append(row)
    return a, det(rows)


def weight(mask, z):
    return prod(p if (mask >> i) & 1 else 1 - p for i, p in enumerate(z))


def cube(n):
    m = n * n
    truth = []
    for mask in range(1 << m):
        z = [(mask >> j) & 1 for j in range(m)]
        a, b = factors(z, n)
        assert a == row_ok(mask, n)
        assert b == (col_ok(mask, n) and rooted(mask, n))
        assert a * b == single(mask, n)
        truth.append(a * b)
    coeff = truth.copy()
    for i in range(m):
        for x in range(1 << m):
            if (x >> i) & 1:
                coeff[x] -= coeff[x ^ (1 << i)]
    assert all(c == truth[x] for x, c in enumerate(coeff) if x.bit_count() <= n)
    assert sum(truth) == factorial(n - 1)
    print(f"n={n}: {len(truth)} determinant checks, {sum(truth)} degree-{n} cycles,"
          f" {sum(v != 0 for v in coeff)} nonzero multilinear coefficients.")


def joint(x, y, z, n, signs):
    """Average over the independently selected column in each row."""
    ans = 1
    for i in range(n):
        terms = []
        for j in range(n):
            p = z[i * n + j]
            u, v = bit(x, n, i, j), bit(y, n, i, j)
            base = (p if u else 1-p) * (p if v else 1-p)
            change = p * (1-p) * (1 if u == v else -1)
            terms.append((base, change))
        base = prod(t[0] for t in terms)
        adj = sum(change * prod(t[0] for k, t in enumerate(terms) if k != j)
                  for j, (_, change) in enumerate(terms))
        ans *= (4 * n) * base + signs[i] * adj
    return ans  # multiplied by (4n)^n


def parity_law():
    n, m = 2, 4
    z = [F(2, 5), F(3, 5), F(5, 12), F(7, 12)]
    laws = []
    for choice in [list(product((-1, 1), repeat=n)), [(-1, -1), (1, 1)]]:
        law = {}
        for x, y in product(range(1 << m), repeat=2):
            law[x | (y << m)] = sum(joint(x, y, z, n, s) for s in choice) / (len(choice) * (4*n)**n)
        assert sum(law.values()) == 1 and min(law.values()) >= 0
        laws.append(law)
    for x, y in product(range(1 << m), repeat=2):
        assert laws[0][x | (y << m)] == weight(x, z) * weight(y, z)
    different = []
    for mask in range(1 << (2*m)):
        tables = []
        for law in laws:
            counts = Counter()
            for u, p in law.items():
                counts[u & mask] += p
            tables.append(counts)
        if tables[0] != tables[1]:
            common = mask & (mask >> m)
            assert all((common >> (i*n)) & ((1 << n) - 1) for i in range(n))
            different.append(mask.bit_count())
    assert min(different) == 2 * n
    values = [sum(p for u, p in law.items() if row_ok(u, n)
                  and col_ok(u >> m, n) and rooted(u >> m, n)) for law in laws]
    assert values[0] == prod(factors(z, n)) and values[0] != values[1]
    print(f"All 256 projections: first difference at {min(different)} bits,"
          f" identity probabilities {values[0]} and {values[1]}.")


def parity_layer(n):
    # Evaluate formal polynomials on integer multiples of an inhomogeneous
    # direction. Forward differences recover every coefficient over Q.
    m = n * n
    direction = [1 + (7 * i + 1) % 5 for i in range(m)]
    left = [x for x in range(1 << m) if row_ok(x, n)]
    right = [y for y in range(1 << m) if col_ok(y, n) and rooted(y, n)]
    even = [s for s in product((-1, 1), repeat=n) if prod(s) == 1]
    values = []
    for t in range(2 * m + 1):
        z = [t * a for a in direction]
        values.append(sum(joint(x, y, z, n, s) for x in left for y in right for s in even))
        assert factors(z, n) == (sum(weight(x, z) for x in left), sum(weight(y, z) for y in right))
    coeff = [F(0)] * len(values)
    basis = [1]
    for k in range(len(values)):
        for i, c in enumerate(basis):
            coeff[i] += F(values[0] * c, factorial(k) * len(even))
        values = [b-a for a, b in zip(values, values[1:])]
        basis = [a - k*b for a, b in zip([0] + basis, basis + [0])]
    hc = sum(prod(direction[i] for i in range(m) if (x >> i) & 1)
             for x in left if single(x, n))
    assert not any(coeff[:n]) and coeff[n] == hc
    print(f"n={n}: scaled parity coefficient at degree {n} equals HC = {hc}.")


def raw_check(n):
    g = Graph()
    flags = [g.bit() for _ in range(n)]
    p = g.node(1, 2)
    q = flags[0]
    all_on = flags[0]
    for v in flags[1:]:
        q = g.either(q, v)
        all_on = g.both(all_on, v)
    put(g.fixed, all_on, 1)
    left = [g.image(v, 0, 2) for v in flags]
    right = [g.image(v, 2, 1) for v in flags]
    slots = [edge(i, j) for i in left for j in right]
    assert len(set(slots) - g.fixed) == n * n and edge(p, q) not in g.fixed
    count, off = [0] * (1 << (n*n)), 0
    for f in colorings(g, g.fixed):
        forbidden = sum(1 << i for i, (a, b) in enumerate(slots) if f[a] == f[b])
        if f[p] == f[q]:
            assert forbidden == 0
            off += 1
        else:
            for x in range(len(count)):
                count[x] += (x & forbidden) == 0
    assert off == 1
    for x, c in enumerate(count):
        transposed = sum(bit(x, n, j, i) << (i*n+j) for i, j in product(range(n), repeat=2))
        assert (c == 0) == (rooted(x, n) and rooted(transposed, n))
        if x.bit_count() <= n:
            assert (c == 0) == single(x, n)
    print(f"{len(count)} independent-edge graphs, {count.count(0)} strongly connected.")


def restriction():
    # Three disjoint paths. Each variable arc runs from an end to a start.
    paths = [[1, 3], [0, 5, 4], [6, 2]]
    n, k = 7, len(paths)
    fixed = sum(1 << (i*n+j) for p in paths for i, j in zip(p, p[1:]))
    for x in range(1 << (k*k)):
        z = fixed + sum(1 << (paths[i][-1]*n + paths[j][0])
                        for i, j in product(range(k), repeat=2) if bit(x, k, i, j))
        assert z.bit_count() == n-k + x.bit_count()
        assert single(z, n) == single(x, k)
    print("All 512 path restrictions preserve the test and the weight shift.")


def corrections():
    # Expand the product of the two multilinear factors in four variables.
    av, bv = zip(*(factors([(x >> k) & 1 for k in range(4)], 2) for x in range(16)))
    a, b = list(av), list(bv)
    for row in (a, b):
        for j in range(4):
            for x in range(16):
                if (x >> j) & 1:
                    row[x] -= row[x ^ (1 << j)]
    terms = Counter()  # (support, repeated positions) for exponents at most two
    for i, j in product(range(16), repeat=2):
        terms[i | j, i & j] += a[i] * b[j]
    for p in (2, 3):
        down = {mask for mask in range(16) for (sup, rep), c in terms.items()
                if c % p and sup.bit_count() <= 2 and (mask & rep) == mask}
        assert sum(3 ** d.bit_count() for d in down) <= len(down)**2
        out = Counter()
        for d in down:
            for (sup, rep), c in terms.items():
                if d & rep != d:
                    continue
                for erase in range(16):
                    if erase & d == erase:
                        out[sup, rep ^ erase] += c * (-1)**(d ^ erase).bit_count()
        assert {k: v % p for k, v in out.items()
                if v % p and sum(j.bit_count() for j in k) == 2} == {(6, 0): 1}
        print(f"F_{p}: {len(down)} correction sets recover the sole 2-cycle monomial.")


def triples(sets):
    """Split nonempty rows into triples, retaining the selected-row tags."""
    result = []
    for t, row in enumerate(sets):
        labels = [(a, j) for a in row for j in range(3)]
        assert labels
        for i, label in enumerate(labels):
            nxt = (i + 1) % len(labels)
            result.append((frozenset({('p', t, i), ('q', t, i), label}), t if i == 0 else None))
            result.append((frozenset({('p', t, nxt), ('q', t, i), ('f', t, i)}), None))
        for i in range(0, len(labels), 3):
            result.append((frozenset(('f', t, i + j) for j in range(3)), None))
    return result


def tagged_covers(rows):
    by_element = {}
    for row, tag in rows:
        for a in row:
            by_element.setdefault(a, []).append((row, tag))

    def visit(remaining, tags):
        if not remaining:
            yield tags
            return
        choices = min(([q for q in by_element[a] if q[0] <= remaining] for a in remaining),
                      key=len)
        for row, tag in choices:
            yield from visit(remaining - row, tags if tag is None else tags | {tag})

    return Counter(visit(frozenset(by_element), frozenset()))


def exact_checks():
    # A two-input AND with a required true result. Source rows come first.
    sets = [{0, (0, 0)}, {0, (0, 1)}, {1, (1, 0)}, {1, (1, 1)}]
    for x, y in product(range(2), repeat=2):
        sets.append({2, (0, 1-x), (1, 1-y), (2, x & y)})
    sets.append({3, (2, 0)})
    assert tagged_covers(triples(sets)) == {frozenset({1, 3, 7, 8}): 1}
    cases = 0
    universe = [{j for j in range(3) if (s >> j) & 1} for s in range(1, 8)]
    for mask in range(1, 1 << len(universe)):
        rows = [r for i, r in enumerate(universe) if mask >> i & 1]
        assert tagged_covers(triples(rows)) == tagged_covers([(frozenset(r), i)
                                                              for i, r in enumerate(rows)])
        cases += 1
    print(f"One pinned AND and {cases} set systems preserve every exact-cover tag.")


def tour_switches():
    rows = list(combinations(range(6), 3))
    total = yes = 0
    for length in (4, 6, 8):
        h = length - 3
        base = [[] for _ in range(7)]
        for t, row in enumerate(rows):
            base[-1].extend(range(t * length, t * length + h))
            for j, a in enumerate(row):
                base[a].append(t * length + h + j)
        succ = {u: v for cycle in base for u, v in zip(cycle, cycle[1:] + cycle[:1])}
        for a, b in combinations(range(len(rows)), 2):
            orbit = set()
            v = 0
            while v not in orbit:
                orbit.add(v)
                t, j = divmod(v, length)
                if t in (a, b):
                    v = t * length + (j + 1) % length
                v = succ[v]
            covers = not set(rows[a]).intersection(rows[b])
            assert (len(orbit) == len(succ)) == covers
            total += 1
            yes += covers
    print(f"{total} two-switch settings at lengths 4, 6, 8: {yes} single tours.")


if __name__ == "__main__":
    assert __debug__
    for n in (2, 3):
        graph_checks(n)
    for n in (2, 3, 4):
        cube(n)
    parity_law()
    for n in (2, 3):
        parity_layer(n)
    raw_check(3)
    restriction()
    corrections()
    exact_checks()
    tour_switches()
