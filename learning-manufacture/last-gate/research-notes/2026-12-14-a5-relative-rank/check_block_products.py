#!/usr/bin/env python3
"""Finite checks for A5_block_products.md and A5_repeated_reads.md."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from random import Random


GROUP = [p for p in permutations(range(5))
         if sum(p[i] > p[j] for i, j in combinations(range(5), 2)) % 2 == 0]
MUL = [[GROUP.index(tuple(p[j] for j in q)) for q in GROUP] for p in GROUP]
INV = [r.index(0) for r in MUL]
G = range(60)


def times(*args):
    v = 0
    for a in args:
        v = MUL[v][a]
    return v


def check_faces():
    """Actually synthesize the point functions out of half-cube moves."""
    comm = {times(x, y, INV[x], INV[y]): (x, y) for x, y in product(G, repeat=2)}
    assert len(comm) == 60 and len(GROUP) == 60
    assert MUL[0] == list(G)

    def inverse(word):
        return [(i, s, INV[g]) for i, s, g in reversed(word)]

    def build(pins, g):
        if len(pins) == 1:
            return [(*pins[0], g)]
        mid = len(pins) // 2
        x, y = comm[g]
        u = build(pins[:mid], x)
        v = build(pins[mid:], y)
        return u + v + inverse(u) + inverse(v)

    checks = 0
    for h in range(2, 6):
        cube = list(product((0, 1), repeat=h))
        for point, g in product(cube, G):
            word = build(list(enumerate(point)), g)
            assert len(word) <= 4 ** (h - 1).bit_length()
            for p in cube:
                value = times(*(x for i, s, x in word if p[i] == s))
                assert value == (g if p == point else 0)
                checks += 1
    print("Point functions evaluated at corners:", checks)


def directed(rows, block):
    """Eliminate incidences. Check the two inequalities separately at each step."""
    current = {(e, x) for e in block for x in rows[e]}
    layers = [current]
    while current:
        degree = Counter(x for _, x in current)
        following = {(e, x) for e, x in current
                     if all(degree[y] > int((e, y) in current)
                            for y in rows[e] if y != x)}
        send = Counter(e for e, _ in following)
        vertices = {x for e in send for x in rows[e]}
        multi = sum(k for k in send.values() if k >= 2)
        assert 4 * len(vertices) >= 7 * len(send)
        assert 2 * len(current) >= 2 * len(vertices) + multi
        assert 2 * len(following) - multi <= 3 * len(send)
        assert 13 * len(following) <= 12 * len(current)
        layers.append(following)
        current = following
    return layers


def check_small_blocks():
    triples = list(combinations(range(7), 3))
    blocks = steps = comparisons = 0
    for size in range(1, 5):
        for rows in combinations(triples, size):
            # For one or two distinct triples expansion is automatic.
            if any(4 * len(set().union(*subset)) < 7 * k
                   for k in range(3, size + 1) for subset in combinations(rows, k)):
                continue
            blocks += 1
            layers = directed(rows, range(size))

            # Independent recursion for escape through a choice of one child.
            def escape(e, x, k):
                if k == 1:
                    return False
                return any(all(escape(f, y, k - 1) for f in range(size)
                               if f != e and y in rows[f]) for y in rows[e] if y != x)

            for k, layer in enumerate(layers, 1):
                for e, x in layers[0]:
                    assert escape(e, x, k) == ((e, x) not in layer)
                    comparisons += 1
            steps += len(layers) - 1
    print("Expanding blocks:", blocks, "directed steps:", steps, "escape checks:", comparisons)


def check_masks(rng):
    """A regular tree through depth four. The last two levels allow continuations."""
    rows = [(0, 1, 2)]
    children = defaultdict(list)
    parent = [None]
    frontier = [0, 1, 2]
    n = 3
    for _ in range(4):
        new = []
        for v in frontier:
            for _ in range(3):
                row = [v, n, n + 1]
                rng.shuffle(row)
                parent.append(v)
                children[v].append(len(rows))
                rows.append(tuple(row))
                new.extend((n, n + 1))
                n += 2
        frontier = new

    blocks = [{0} | {i for i in range(1, len(rows)) if rng.randrange(3) != 0}
              for _ in range(2)]
    assert len(blocks[0] & blocks[1]) > 1
    layers = [directed(rows, b) for b in blocks]
    depth_bound = max(len(layer) for layer in layers) - 1
    for layer in layers:
        while len(layer) <= depth_bound:
            layer.append(set())
    pieces = {}
    masks = {}
    used = {0}
    continuations = [0, 0]
    # Signed indices 1,2,3,4 in the interleaved product.
    for i, piece in enumerate([(1, 2), (3,), (4,)]):
        pieces[i] = piece
    p, q = rng.randrange(60), rng.randrange(60)
    masks.update({0: (0, p), 1: (INV[p], q), 2: (INV[q], 0)})

    def assign(row_id, parts):
        used.add(row_id)
        row = rows[row_id]
        j = row.index(parent[row_id])
        x, y = rng.randrange(60), rng.randrange(60)
        left, right = masks[parent[row_id]]
        options = [((left, right), (INV[right], x), (INV[x], y)),
                   ((x, INV[left]), (left, right), (INV[right], y)),
                   ((x, y), (INV[y], INV[left]), (left, right))]
        for offset in (1, 2):
            pos = (j + offset) % 3
            assert row[pos] not in pieces
            pieces[row[pos]] = parts[offset - 1]
            masks[row[pos]] = options[j][pos]

    def carry(v, depth, level):
        piece = pieces[v]
        if not piece:
            return
        reverse = tuple(-s for s in reversed(piece))
        for e in children[v]:
            if depth:
                cut = (len(reverse) + 1) // 2
                assign(e, (reverse[:cut], reverse[cut:]))
            else:
                assert len(piece) == 1
                family = (abs(piece[0]) - 1) % 2
                if e not in blocks[family]:
                    continue
                assert level > 0 and (e, v) not in layers[family][level]
                j = rows[e].index(v)
                kids = [rows[e][(j + offset) % 3] for offset in (1, 2)]
                choice = next(i for i, u in enumerate(kids)
                              if all((f, u) not in layers[family][level - 1]
                                     for f in children[u]))
                assign(e, (reverse, ()) if choice == 0 else ((), reverse))
                continuations[family] += 1
            for u in rows[e]:
                if u != v:
                    carry(u, max(depth - 1, 0), level if depth else level - 1)

    for v in range(3):
        carry(v, 2, depth_bound)
    assert min(continuations) > 0
    filler = [rng.randrange(60) for _ in range(n)]

    def outputs(array):
        z = filler.copy()
        for v, word in pieces.items():
            l, r = masks[v]
            letters = [array[s - 1] if s > 0 else INV[array[-s - 1]] for s in word]
            z[v] = times(l, *letters, r)
        values = [times(z[a], z[b], z[c]) for a, b, c in rows]
        assert values[0] == times(*array)
        for e in used - {0}:
            assert values[e] == times(masks[rows[e][0]][0], masks[rows[e][2]][1])
        return values

    baseline = [11, 37, 29, 19]
    ref = outputs(baseline)
    seen = [set(), set()]
    checks = 0
    for i, x in product(range(4), G):
        array = baseline.copy()
        array[i] = x
        values = outputs(array)
        for e in range(1, len(rows)):
            if values[e] != ref[e]:
                assert e not in blocks[i % 2]
                seen[i % 2].add(e)
            checks += 1
    assert all(seen) and seen[0].isdisjoint(seen[1])
    print("Masked row comparisons:", checks, "continuations:", continuations,
          "overlap:", len(blocks[0] & blocks[1]))


def check_proofs(rng):
    """Enumerate chain descriptions, then compare their union with gate semantics."""
    n = 5
    inputs = list(product((0, 1), repeat=n))
    universe = (1 << len(inputs)) - 1
    unary = [sum(x[i] << j for j, x in enumerate(inputs)) for i in range(n)]
    literals = unary + [universe ^ value for value in unary]

    # Repeated subcircuits, overlapping alternatives, and separate jumps.
    graphs = [
        [("|", 0, 1), ("&", 10, 2), ("&", 3, 10), ("|", 11, 12), ("&", 13, 4)],
        [("&", 0, 1), ("|", 10, 2), ("&", 11, 11), ("|", 12, 4), ("&", 13, 8)],
        [("&", 0, 1), ("&", 5, 2), ("|", 10, 11), ("&", 12, 3), ("|", 13, 8)],
    ]
    for _ in range(35):
        ops = []
        last = rng.randrange(2 * n)
        for j in range(7):
            ops.append((rng.choice(["&", "|"]), last, rng.randrange(2 * n + j)))
            last = 2 * n + j
        graphs.append(ops)
    stats = Counter()
    for ops in graphs:
        gates = [None] * (2 * n) + ops
        values = literals.copy()
        proof_counts = [[int(bool(val & (1 << j))) for j in range(len(inputs))]
                        for val in values]
        p = [tuple(int(i % n == j) for j in range(n)) for i in range(2 * n)]
        for op, u, v in ops:
            values.append(values[u] & values[v] if op == "&" else values[u] | values[v])
            proof_counts.append([a * b if op == "&" else a + b
                                 for a, b in zip(proof_counts[u], proof_counts[v])])
            p.append(tuple(a + b if op == "&" else max(a, b) for a, b in zip(p[u], p[v])))
        root = len(gates) - 1
        for B in (2, 3, 4, 5):
            level = [sum(row) // B for row in p]

            def small(mask, allowed):
                # Full truth-table test of independence from all excluded bits.
                assert len(allowed) < B
                table = {}
                for j, x in enumerate(inputs):
                    key = tuple(x[i] for i in sorted(allowed))
                    answer = (mask >> j) & 1
                    assert table.setdefault(key, answer) == answer
                stats["factors"] += 1
                return mask

            @cache
            def describe(v):
                if not level[v]:
                    return [(small(values[v], {i for i in range(n) if p[v][i]}),)]
                # reach[u] is the truth table of "some same-level chain v -> u".
                reach = {v: universe}
                pieces = []
                for u in range(v, -1, -1):
                    if u not in reach:
                        continue
                    assert level[u] == level[v]
                    allowed = {i for i in range(n) if p[v][i] > p[u][i]}
                    side = small(reach[u], allowed)
                    op, l, r = gates[u]
                    if op == "|":
                        for w in (l, r):
                            if level[w] == level[u]:
                                reach[w] = reach.get(w, 0) | side
                            else:
                                pieces.extend((side,) + tail for tail in describe(w))
                    elif max(level[l], level[r]) == level[u]:
                        w, other = (l, r) if level[l] == level[u] else (r, l)
                        assert level[other] == 0
                        reach[w] = reach.get(w, 0) | (side & values[other])
                        stats["side branches"] += 1
                    else:
                        pieces.extend((side,) + x + y for x, y in product(describe(l), describe(r)))
                return pieces

            combined = 0
            unique = max(proof_counts[root]) <= 1
            stats["unique" if unique else "ambiguous"] += 1
            for piece in describe(root):
                assert len(piece) <= 4 * level[root] + 1
                mask = universe
                for factor in piece:
                    mask &= factor
                if unique:
                    assert combined & mask == 0
                combined |= mask
                stats["descriptions"] += 1
            assert combined == values[root]
    assert stats["side branches"] and stats["unique"] and stats["ambiguous"]
    print("Proof tests:", dict(stats))


def check_records(rng):
    """All cut sets and all candidate bits on small DAGs with arbitrary binary gates."""
    n, size = 4, 5
    checks = count_tests = 0

    def apply(table, a, b):
        return (table >> (2 * a + b)) & 1

    for _ in range(12):
        # The previous gate is always reused along the main chain.
        ops = [(rng.randrange(16), n + j - 1, rng.randrange(n + j)) for j in range(size)]
        root = n + size - 1
        for chosen in product((0, 1), repeat=size - 1):
            D = [n + j for j, b in enumerate(chosen) if b] + [root]
            # Forward counts, including both wires from a repeated source.
            weight = [1] * n
            W = 0
            for i, (_, u, v) in enumerate(ops, n):
                w = weight[u] + weight[v]
                W += w if i in D else 0
                weight.append(0 if i in D else w)

            # Independently unfold each obligation and check heavy-first storage.
            def visit(g, start):
                if g < n:
                    return 1, 0
                if g in D and g != start:
                    return 0, 0
                _, u, v = ops[g - n]
                (a, pa), (b, pb) = sorted([visit(u, start), visit(v, start)], reverse=True)
                return a + b, max(pa, pb + int(b > 0))

            pairs = [visit(g, g) for g in D]
            assert W == sum(w for w, _ in pairs)
            assert all(pending <= max(0, w.bit_length() - 1) for w, pending in pairs)
            count_tests += 1
            for x in product((0, 1), repeat=n):
                actual = list(x)
                for table, u, v in ops:
                    actual.append(apply(table, actual[u], actual[v]))
                for bits in product((0, 1), repeat=len(D)):
                    record = dict(zip(D, bits))
                    rebuilt = list(x)
                    for table, u, v in ops:
                        left = record.get(u, rebuilt[u])
                        right = record.get(v, rebuilt[v])
                        rebuilt.append(apply(table, left, right))
                    passed = all(rebuilt[i] == record[i] for i in D)
                    assert passed == (tuple(actual[i] for i in D) == bits)
                    checks += 1
    print("Cut path counts:", count_tests, "candidate records:", checks)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    check_faces()
    check_small_blocks()
    check_masks(Random(1512))
    check_proofs(Random(1513))
    check_records(Random(1514))
