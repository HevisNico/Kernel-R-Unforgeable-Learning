"""Reproduce the one-edge experiment. Python 3.10+ with assertions enabled."""

from collections import Counter
from itertools import combinations, product

from closure import Closure
from moments import Row, ZERO, adjacency, girth, verify
from reset import (
    CONTROL, INSERT, QUERY, SELECT, SWITCH, colorings, controls, different,
    expand, expanded_basis, graph, independent, lift, old_basis, replacement,
    split_edges, split_rows, switches,
)


def rank(rows):
    return sum(1 for _ in independent(rows))


def proper(word, edges):
    return all(word[i] != word[j] for i, j in edges)


def graphs(n):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        yield [pair for i, pair in enumerate(pairs) if mask & (1 << i)]


def check_blocks():
    words = controls()
    assert len(words) == 612 and all(proper(w, CONTROL) for w in words)
    off = [w for w in words if different(w, SELECT)]
    kept = [w for w in off if different(w, INSERT)]
    split = [w for w in words if not different(w, SELECT)
             and different(w, INSERT) and different(w, QUERY)]
    assert (len(off), rank(off), len(kept), rank(kept)) == (348, 22, 216, 21)
    assert not any(different(w, QUERY) for w in kept)
    assert len(split) == 60
    print("control: off 348 rank 22, surviving off 216 rank 21, active splits 60")
    # Check the switch separately from its backtracking enumerator.
    table, changes = switches()
    direct = {w for w in product(range(3), repeat=13) if proper(w, SWITCH)}
    assert direct == {key + w for key, block in table.items() for w in block}
    assert len(changes) == 9
    print(f"switch: 81 boundaries, {len(direct)} colorings, 9 private directions")


def check_sources():
    table, _ = switches()
    # Enumerate control states that split QUERY after insertion, then project
    # each independent block through its exact four-port table.
    selectors = {(w[2], w[4]) for w in controls()
                 if different(w, INSERT) and different(w, QUERY)}
    counts = Counter()
    for n in range(6):
        for edges in graphs(n):
            size, old = graph(n, edges)
            basis = list(old_basis(n, edges))
            assert size == len(basis) == rank(basis)
            assert all(len(w) == size and proper(w, old) for w in basis)
            assert all(different(w, INSERT) and not different(w, QUERY)
                       for w in basis[:-1])
            assert not different(basis[-1], INSERT) and different(basis[-1], QUERY)
            direct, projected = set(), set()
            for data in product(range(3), repeat=n):
                if proper(data, edges):
                    direct.add(data)
                if any(all(table[x, y, data[i], data[j]] for i, j in edges)
                       for x, y in selectors):
                    projected.add(data)
            assert direct == projected
            counts[bool(projected)] += 1
            if projected:
                w = replacement(edges, min(projected))
                assert proper(w, old + [INSERT]) and different(w, QUERY)
                assert rank(basis[:-1] + [w]) == size
    print(f"all labeled sources through order 5: {sum(counts.values())}, "
          f"replaceable {counts[True]}, forced {counts[False]}")


def check_split():
    edges = split_edges()
    g = adjacency(67, edges)
    assert len(edges) == 162 and girth(g) == 6
    seen = {2}
    for _ in range(5):
        seen |= set().union(*(g[i] for i in seen))
    assert 66 not in seen
    count, blocks = split_rows()
    assert count == 8146
    for a, b in product(range(3), repeat=2):
        if a == b:
            continue
        rows = [tuple((a + (b-a)*x) % 3 for x in block) for block in blocks]
        assert all(proper(w[:2] + (a,) + w[2:] + (b,), edges) for w in rows)
        assert rank(tuple((x-y) % 3 for x, y in zip(row, rows[0]))
                    for row in rows[1:]) == 65
    print("split block: 67 vertices, 162 edges, girth 6, equal ends impossible, "
          "8146 extensions per unequal pair, affine rank 65")


def check_expansion(source, name):
    """Check all expanded rows by blocks, without a dense N by N matrix."""
    order, old = graph(4, source)
    size, edges = expand(order, old)
    assert size == 2622 + 4 + 1309 * len(source)
    # Check girth directly, even with both tested edges present.
    g = adjacency(size, edges + [INSERT, QUERY])
    for i, neighbors in enumerate(g):
        second = set()
        for j in neighbors:
            assert not (g[j] & neighbors) and not (second & g[j])
            second.update(g[j] - {i})
        assert all(not (second & g[j]) for j in second)

    compact = list(old_basis(4, source))
    assert rank(compact) == order
    rows = expanded_basis(compact, old)
    ref = next(rows)
    assert ref[:order] == compact[0] and proper(ref, edges + [INSERT])
    assert not different(ref, QUERY)
    checked = 1
    for k in range(len(old)):
        start = order + 65 * k
        stop = start + 65
        directions = []
        for _ in range(65):
            row = next(rows)
            # All other edges keep the reference row's proper endpoints.
            assert row[:start] == ref[:start] and row[stop:] == ref[stop:]
            assert proper(row, edges[162*k:162*(k+1)])
            directions.append(tuple((x-y) % 3 for x, y in
                                    zip(row[start:stop], ref[start:stop])))
            checked += 1
        assert rank(directions) == 65
    for base in compact[1:]:
        row = next(rows)
        assert row[:order] == base and len(row) == size and proper(row, edges)
        assert different(row, INSERT) == (base != compact[-1])
        assert different(row, QUERY) == (base == compact[-1])
        checked += 1
    assert next(rows, None) is None and checked == size
    data = next((w for w in product(range(3), repeat=4) if proper(w, source)), None)
    if data is not None:
        repair = replacement(source, data)
        extended = repair + tuple(x for choices in lift(repair, old) for x in choices[0])
        assert proper(extended, edges + [INSERT, QUERY])
    print(f"{name}: checked {checked} expanded basis rows, one rejected, "
          f"{len(edges)} old edges")


def check_deleted_edge(joined):
    # Each orbit under color permutation has one word starting with (0, 1).
    edges = [e for e in joined if e != (2, 58)]
    words = list(colorings(66, edges, ((0, 0), (1, 1))))
    assert len(words) == 8333 and all(proper(w, edges) for w in words)
    equal = [(i, j) for i, j in combinations(range(66), 2)
             if all(w[i] == w[j] for w in words)]
    assert equal == [(2, 58)]
    assert all((w[0]+w[9]-w[10]+w[20]+w[21]+w[43]-w[50]-w[53]+w[58]) % 3 == 0
               for w in words)
    # Every permutation of three colors is affine. Add the translation direction.
    assert rank(words + [(1,) * 66]) == 64
    print("deleted edge: 49998 colorings, rank 64, one forced pair, one further law")


def check_dual():
    counts = []
    for n in range(1, 7):
        total = 0
        for edges in graphs(n):
            g = adjacency(n, edges)
            if girth(g) >= 6:
                verify(g)
                total += 1
        counts.append(total)
    assert counts == [1, 2, 7, 38, 291, 2992]
    print(f"symbolic extension: {sum(counts)} labeled graphs of girth >= 6, "
          f"orders 1 to 6: {counts}")
    heawood = adjacency(14, [(i, 7+(i+t) % 7) for i in range(7) for t in (0, 1, 3)])
    assert girth(heawood) == 6 and verify(heawood) == 85
    # Rejoin the split ends. This graph has no coloring.
    joined = [tuple(sorted((i, 2 if j == 66 else j))) for i, j in split_edges()]
    g = adjacency(66, joined)
    assert girth(g) == 6 and next(colorings(66, joined, ((0, 0), (1, 1))), None) is None
    assert (0, 1) in joined and verify(g) == 2050
    print("symbolic extension: Heawood 85 free moments, uncolorable block 2050")
    check_deleted_edge(joined)


def check_closure():
    cycle = [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]
    c = Closure(adjacency(5, cycle))
    target = sum((c.square(i, (i+2) % 5) for i in range(5)), ZERO)
    assert not c.contains(target)
    c.sweep()
    assert c.contains(target)
    print("pentagon: sum of squared diagonals recovered in one sweep")

    kept = CONTROL + (SELECT, INSERT)
    g = adjacency(22, kept)
    assert girth(g) == 5
    c = Closure(g)
    delta = c.difference(*QUERY)
    c.sweep()
    assert not c.contains(delta) and not c.contains(c.square(*QUERY))
    c.saturate()
    assert c.contains(delta) and not c.contains(Row(1))
    print("22 vertices: one sweep misses equality, saturation recovers it")
    h = Closure(adjacency(22, kept + (QUERY,)))
    h.sweep()
    assert not h.contains(Row(1))
    h.saturate()
    assert h.contains(Row(1))
    print("22 vertices plus queried edge: saturation derives 1")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that checks execute.")
    check_blocks()
    check_sources()
    check_split()
    k4 = list(combinations(range(4), 2))
    check_expansion(k4[:-1], "K4 minus one edge")
    check_expansion(k4, "K4")
    check_dual()
    check_closure()
