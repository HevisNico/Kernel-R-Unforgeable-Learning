"""Finite tests for the cubic gate bound. Python 3.10+, standard library."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random


def apply(g, x, y, full):
    """Bit-parallel Boolean gate. Entry 2*a+b is the value at (a,b)."""
    z = 0
    if g & 1:
        z |= (full ^ x) & (full ^ y)
    if g & 2:
        z |= (full ^ x) & y
    if g & 4:
        z |= x & (full ^ y)
    if g & 8:
        z |= x & y
    return z


def formula_families():
    """Close the induction step on disjoint formal parameters up to rank 3."""
    # At zero and one parameter use the largest possible augmented family.
    # A larger child family can only enlarge the family's image at its parent.
    families = {0: {(v, frozenset((0, 1))) for v in range(2)},
                1: {(v, frozenset(range(4))) for v in range(4)}}
    cases = 0
    for r in (2, 3):
        families[r] = set()
        full = (1 << (1 << r)) - 1
        for a in range(1, r):
            b = r - a

            def lift(f, shift, length):
                return sum(((f >> ((i >> shift) % (1 << length))) & 1) << i
                           for i in range(1 << r))

            for (u, left), (v, right) in product(families[a], families[b]):
                x, y = lift(u, 0, a), lift(v, a, b)
                lset = [lift(f, 0, a) for f in left]
                rset = [lift(f, a, b) for f in right]
                for gate in range(16):
                    base = apply(gate, x, y, full)
                    values = {0, full, base, full ^ base}
                    values.update(apply(gate, z, y, full) for z in lset)
                    values.update(apply(gate, x, z, full) for z in rset)
                    assert len(values) <= 4 * r
                    families[r].add((base, frozenset(values)))
                    cases += 1
        # A child with no parameters can pass, complement or collapse the
        # other child. Include all the collapsed cases and close under NOT.
        for f, values in list(families[r]):
            families[r].add((full ^ f, frozenset(full ^ v for v in values)))
            for const in (0, full):
                families[r].add((const, frozenset((0, full, f, full ^ f))))
    print(f"Formula combinations {cases}, maximum augmented sizes "
          f"{[max(len(s) for _, s in families[i]) for i in range(4)]}")


def make_dag(rng, m):
    """Every gate reaches the output. Two background bits have all four settings."""
    pool = list(range(m - rng.randrange(3))) + [m, m + 1]
    pool.extend(rng.choices(pool, k=rng.randrange(4)))
    gates = {}
    while len(pool) > 1:
        left = pool.pop(rng.randrange(len(pool)))
        right = pool.pop(rng.randrange(len(pool)))
        node = m + 2 + len(gates)
        gates[node] = (left, right, rng.randrange(16))
        pool.append(node)
        if len(pool) > 1 and len(gates) < m and rng.randrange(5) == 0:
            pool.append(rng.choice(list(gates)))
    return gates, pool[0]


def validate_dag(m, gates, out, k):
    ports = Counter([out])
    for u, v, _ in gates.values():
        ports.update((u, v))
    branch = {g for g in gates if ports[g] >= 2}
    repeated = {i for i in range(m) if ports[i] >= 2}
    d = sum(ports[i] > 0 for i in range(m))
    excess = len(gates) - d + 1
    trees = {}
    # Flat postfix expressions make distinct occurrences of one source explicit.
    def visit(i):
        if i in trees:
            return [('p', i)], 0
        if i not in gates:
            data = i < m and i not in repeated
            return [('d' if data else 'p', i)], int(data)
        u, v, gate = gates[i]
        l, a = visit(u)
        r, b = visit(v)
        expr = l + r + [('g', gate)]
        if i in branch or i == out or a + b >= k:
            trees[i] = expr
            return [('p', i)], 0
        return expr, a + b

    visit(out)
    extra = len(trees) - len(branch) - 1
    assert 0 <= extra <= d // k
    leaves = {i: [v for op, v in expr if op == 'd'] for i, expr in trees.items()}
    params = {i: [v for op, v in expr if op == 'p'] for i, expr in trees.items()}
    assert max(map(len, leaves.values())) <= 2 * k
    assert sorted(x for group in leaves.values() for x in group) == [
        i for i in range(m) if ports[i] == 1]
    total = sum(map(len, params.values()))
    assert total == excess + len(branch) + len(repeated) + extra
    pure = {i for i in trees if not params[i]}

    def evaluate(active):
        val = [15 * int(i in active) for i in range(m)] + [10, 12]
        for u, v, gate in gates.values():
            val.append(apply(gate, val[u], val[v], 15))
        return val

    zero = evaluate(set())
    frozen = pure | repeated
    assert all(zero[i] in (0, 15) for i in frozen)
    conflicts = set()
    groups = defaultdict(list)
    for i in range(m):
        if not ports[i]:
            groups[None].append(i)
        if i in repeated:
            groups['high', i].append(i)
    h = 0
    capacity = 1 + len(repeated)
    for root, expr in trees.items():
        local = leaves[root]
        conflicts.update(tuple(sorted(p)) for p in combinations(local, 2))
        for p in params[root]:
            if p in frozen:
                sources = [p] if p in repeated else leaves[p]
                conflicts.update(tuple(sorted(pair)) for pair in product(sources, local))
                h += 1
        r = sum(p not in frozen for p in params[root])
        full = (1 << (1 << r)) - 1
        formal = [sum(((j >> i) & 1) << j for j in range(1 << r)) for i in range(r)]

        def response(active):
            stack, values = [], iter(formal)
            for op, v in expr:
                if op == 'd':
                    stack.append(full * int(v == active))
                elif op == 'p':
                    stack.append(full * int(bool(zero[v])) if v in frozen else next(values))
                else:
                    y = stack.pop()
                    x = stack.pop()
                    stack.append(apply(v, x, y, full))
            assert len(stack) == 1
            return stack[0]

        base = response(None)
        fs = {0, full, base, full ^ base}
        for v in local:
            f = response(v)
            fs.add(f)
            groups[None if f == base else (root, f)].append(v)
        assert len(fs) <= max(2, 4*r)
        capacity += max(1, 4*r-1)
    assert h >= 2*len(repeated)+len(pure)-1
    mid = len(repeated) + 1 + 4*total - len(trees) + 2*len(pure) - 2*h
    assert len(groups) <= capacity <= mid <= 7*excess + 3*extra + 2
    cells = [g[j:j+2] for g in groups.values() for j in range(0, len(g), 2)]
    assert sorted(v for cell in cells for v in cell) == list(range(m))
    count = 0
    for t in (1, 2, 3):
        for selected in combinations(cells, t):
            if all(len(c) == 1 for c in selected):
                continue
            if any(tuple(sorted(pair)) in conflicts for x, y in combinations(selected, 2)
                   for pair in product(x, y)):
                continue
            # All the choices and all four background inputs are compared.
            assert len({evaluate(set(active))[out] for active in product(*selected)}) == 1
            count += 1
    return count, len(pure), len(branch), extra, h


def check_cuts():
    rng = Random(20261219)
    stats = [0] * 5
    for _ in range(800):
        m = rng.randrange(8, 18)
        gates, out = make_dag(rng, m)
        stats = [x+y for x, y in zip(stats, validate_dag(m, gates, out, rng.randrange(2, 6)))]
    assert min(stats) > 0
    print(f"DAGs 800, nontrivial compatible cell sets {stats[0]}, four contexts each")
    print(f"Pure trees {stats[1]}, branch gates {stats[2]}, extra cuts {stats[3]}, frozen ports {stats[4]}")
    # High input a is used twice. Ignoring source conflicts would make this fail.
    def bad(a, b, c):
        return (a & b) | (a & (1-c))
    assert bad(0, 1, 0) == bad(0, 0, 1)
    assert bad(1, 1, 0) != bad(1, 0, 1)


def check_overlap():
    clauses = [sum(int(row & mask != pattern) << row for row in range(64))
               for mask in range(64) if mask.bit_count() == 3
               for pattern in range(64) if pattern & mask == pattern]
    assert len(set(clauses)) == 160
    both = [(a & b).bit_count() for a, b in combinations(clauses, 2)]
    assert max(both) == 52 and all(c.bit_count() == 56 for c in clauses)
    print(f"Signed triple pairs {len(both)}, maximum joint survival {max(both)}/64")

    # Two independent groups of four variables. Within a group the two
    # positive clauses share two variables, attaining the overlap bound.
    def hit(row, choices):
        return all((row >> (4*i)) & (3 | (4 << ch)) for i, ch in enumerate(choices))

    survival = [tuple(int(hit(row, bits)) for bits in product(range(2), repeat=2))
                for row in range(256)]
    collision = common = 0
    for a, b in product(survival, repeat=2):
        weights = [sum(x > y for x, y in zip(r, s)) for r, s in ((a, b), (b, a))]
        collision += sum(w*w for w in weights)
        common += sum(a)**2 + sum(b)**2
        # All public label signs can be used by the predictor.
        avg = sum(abs(weights[0] + sign*weights[1]) for sign in (-1, 1))
        assert avg**2 <= 4 * sum(w*w for w in weights)
    assert collision <= common
    assert Fraction(common, 256**2 * 16) == 2 * Fraction(7, 8)**2 * Fraction(27, 28)**2
    print(f"Two-row tables {256**2}, sole-survivor collision {Fraction(collision, 256**2 * 16)}")


def check_projections():
    # The slot code is p,u,v with two prefix bits and two single-bit suffixes.
    # A permutation of slot numbers is immaterial for exhaustive tests.
    rows = [r for n in range(5) for r in combinations(range(16), n)]

    def recover(row, marked):
        kept = set(row) - marked
        left = sorted({(x >> 2, (x >> 1) & 1) for x in kept})
        right = sorted({(x >> 2, x & 1) for x in kept})
        bad = any(len(arr) != len({p for p, _ in arr}) for arr in (left, right))
        assert bad == (len(kept) != len({x >> 2 for x in kept}))
        if bad:
            return False
        assert [p for p, _ in left] == [p for p, _ in right]
        back = [(p << 2) + (u << 1) + v for (p, u), (_, v) in zip(left, right)]
        assert sorted(back + list(marked.intersection(row))) == list(row)
        # Reverse direction, one occupancy bit per block and a final AND.
        digits = {i >> 2: ((i >> 1) & 1, i & 1) for i in kept}
        inverse = set(marked.intersection(row))
        for i in set(range(16)) - marked:
            block = i >> 2
            u, v = digits.get(block, (0, 0))
            if (block in digits and (i >> 1) & 1 == u) and (i & 1) == v:
                inverse.add(i)
        assert sorted(inverse) == list(row)
        return True

    good = sum(recover(row, set()) for row in rows)
    for start in range(0, len(rows), 7):
        batch = rows[start:start+7]
        marked = {z for row in batch for x, y in combinations(row, 2)
                  if x >> 2 == y >> 2 for z in (x, y)}
        assert all(recover(row, marked) for row in batch)
    print(f"Sparse vectors {len(rows)}, {good} clean, all reconstructed after marking")


def check_neighborhoods():
    """Every subset of the four-cube and three cutoffs for the centers."""
    m = 4
    ball = [sum(1 << (x ^ (1 << i)) for i in range(m)) for x in range(1 << m)]
    assert max((a & b).bit_count() for a, b in combinations(ball, 2)) == 2
    count = 0
    for keys in range(1, 1 << (1 << m)):
        b = keys.bit_count()
        for q in (2, 3, 4):
            stars = [s & keys for s in ball if (s & keys).bit_count() >= q]
            assert sum(s.bit_count() for s in stars) <= b + len(stars)*(len(stars)-1)
            graph = {}
            for x in range(16):
                if keys >> x & 1:
                    adj = 0
                    for i in range(m):
                        adj |= ball[x ^ (1 << i)]
                    adj &= keys ^ (1 << x)
                    for star in stars:
                        if star >> x & 1:
                            adj &= ~star
                    graph[x] = adj
            twice = sum(a.bit_count() for a in graph.values())
            paths = sum(a.bit_count()*(a.bit_count()-1) for a in graph.values())
            assert twice**2 - twice*b <= b*paths <= b*(6*b*b+2*q*twice)
            count += 1
    print(f"Distance-two graphs {count}")


def check_hashing():
    """Independent, possibly unequal table-index laws on three buckets."""
    choices = [(1, 1, 0), (0, 1, 1), (1, 0, 1), (1, 1, 1)]
    count = 0
    for masks in product(choices, repeat=4):
        counts = Counter()
        for order in product(*[[j for j, v in enumerate(mask) if v] for mask in masks]):
            bits = 0
            for j in order:
                bits ^= 1 << j
            counts[bits] += 1
        atom = max(Fraction(1, sum(mask)) for mask in masks)
        assert Fraction(max(counts.values()), sum(counts.values())) <= 3*atom*atom
        count += 1

    # Test the prescriptions and the two conflict repairs on labeled subsets.
    rng = Random(86001)
    repaired = 0
    for _ in range(100):
        keys = rng.sample(range(256), 45)
        labels = {x: rng.randrange(2) for x in keys}
        stars = {a: {i: labels[a ^ (1 << i)] for i in range(8)
                     if (a ^ (1 << i)) in labels} for a in range(256)}
        stars = {a: vals for a, vals in stars.items() if len(vals) >= 4}
        demands = [{a: vals[i] for a, vals in stars.items() if i in vals}
                   for i in range(8)]
        raw = {i for i in range(8) if len(demands[i]) > 2}
        tables = [{a: rng.randrange(2) for a in stars} for _ in range(6)]
        h = {}
        for i, wanted in enumerate(demands):
            if i in raw:
                continue
            allowed = [j for j, tab in enumerate(tables)
                       if all(tab[a] == y for a, y in wanted.items())]
            if not allowed:
                allowed = [len(tables)]
                tables.append({a: wanted.get(a, 0) for a in stars})
            h[i] = rng.choice(allowed)
        for vals in stars.values():
            for i, j in combinations(vals, 2):
                if i not in raw and j not in raw and vals[i] != vals[j]:
                    assert h[i] != h[j]
        def shorten(x):
            s = sum(x & (1 << i) for i in raw)
            for i, j in h.items():
                if x >> i & 1:
                    s ^= 1 << (8+j)
            return s
        out = {x: shorten(x) for x in keys}
        for stage in range(2):
            if stage:
                cols = [rng.randrange(64) for _ in range(max(out.values()).bit_length())]
                for x, word in out.items():
                    out[x] = 0
                    for i, col in enumerate(cols):
                        if word >> i & 1:
                            out[x] ^= col
            patch = 0
            for x, y in combinations(keys, 2):
                if out[x] == out[y] and labels[x] != labels[y]:
                    patch |= (x ^ y) & -(x ^ y)
                    repaired += 1
            out = {x: (word << 8) | (x & patch) for x, word in out.items()}
            assert all(labels[x] == labels[y] or out[x] != out[y]
                       for x, y in combinations(keys, 2))
    assert repaired > 0
    print(f"Four-index laws {count}, conflicting pairs repaired {repaired}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    formula_families()
    check_cuts()
    check_overlap()
    check_projections()
    check_neighborhoods()
    check_hashing()
