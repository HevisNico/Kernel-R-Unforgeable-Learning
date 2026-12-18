"""Independent finite checks for the collective decision notes."""

from collections import Counter
from itertools import combinations, product
from math import comb

from span import basis, contract, initial, insert


def colorings(n, edges, prefix=()):
    """Enumerate proper colorings only for the small controls."""
    previous = [[] for _ in range(n)]
    for i, j in edges:
        previous[max(i, j)].append(min(i, j))
    row = list(prefix)
    assert all(row[i] != row[j] for i in range(len(row)) for j in previous[i])

    def extend():
        i = len(row)
        if i == n:
            yield tuple(row)
            return
        for color in range(3):
            if all(row[j] != color for j in previous[i]):
                row.append(color)
                yield from extend()
                row.pop()

    yield from extend()


def component_term(n, edges):
    parts = list(range(n))
    for a, b in edges:
        old, new = parts[a], parts[b]
        parts = [new if x == old else x for x in parts]
    return (-1)**len(edges) * 3**len(set(parts))


def check_counts():
    total = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        sums = []
        direct = []
        for mask in range(1 << len(pairs)):
            edges = [e for j, e in enumerate(pairs) if mask >> j & 1]
            sums.append(component_term(n, edges))
            direct.append(sum(1 for _ in colorings(n, edges)))
        # Sum over all edge subsets of each graph.
        for j in range(len(pairs)):
            for mask in range(len(sums)):
                if mask >> j & 1:
                    sums[mask] += sums[mask ^ (1 << j)]
        assert sums == direct
        total += len(sums)
        for j in range(len(pairs)):
            outcomes = {}
            for mask, count in enumerate(sums):
                if mask >> j & 1:
                    continue
                outcomes.setdefault(count, set()).add(sums[mask | (1 << j)] > 0)
            assert any(len(s) > 1 for s in outcomes.values()) == (n == 5)
    print(f"Component sums agree on {total} labeled graphs of orders 1..5")

    base = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)]

    def transition(n, graph):
        return tuple(sum(1 for _ in colorings(n, graph + extra)) for extra in ([], [(2, 3)]))

    first = base + [(0, 4)]
    swap = [0, 1, 2, 4, 3]
    second = [(swap[i], swap[j]) for i, j in first]
    data = [transition(4, base), transition(5, first), transition(5, second)]
    assert data == [(6, 0), (12, 0), (12, 6)]
    print(f"Before and after CD: {data}")


def matching(k, blocked):
    # Hub 0, pairs (a_i,b_i) in order, and the extra vertex w.
    n = 2 * k + 2
    w = n - 1
    tests = [(i, i + 1) for i in range(1, 2 * k, 2)]
    old = [(0, i) for i in range(1, n)]
    old.extend((i, i + 1) for i in range(2, 2 * k, 2))
    old.extend([(2 * k, w if blocked else 1), (1, w)])
    assert len(set(map(frozenset, old + tests))) == len(old + tests)
    assert len({i for e in tests for i in e}) == 2 * k
    return n, old, tests


def check_matching():
    sides = 0
    for k in range(2, 13):
        for blocked in (False, True):
            n, old, tests = matching(k, blocked)
            counts = Counter(sum((z[i] != z[j]) << p for p, (i, j) in enumerate(tests))
                             for z in colorings(n, old))
            for pattern in range(1 << k):
                correct = (pattern.bit_count() - k + int(blocked)) % 2 == 0
                assert counts[pattern] == 6 * correct
            # Projections missing one position suffice for every proper projection.
            for j in range(k):
                marginal = Counter()
                for pattern, count in counts.items():
                    marginal[pattern & ~(1 << j)] += count
                assert len(marginal) == 1 << (k - 1) and set(marginal.values()) == {6}
                sides += 1
            if k <= 6:
                for subset in range(1 << k):
                    added = [e for j, e in enumerate(tests) if subset >> j & 1]
                    number = sum(1 for _ in colorings(n, old + added))
                    assert number == sum(c for p, c in counts.items() if p & subset == subset)
            assert sum(1 for _ in colorings(n, old + tests)) == (0 if blocked else 6)
        if k in (2, 3, 6, 12):
            print(f"k={k}: {n} vertices, {sum(counts.values())} histories per side,"
                  " full counts 6 and 0")
    print(f"All {sides} one-position deletions are uniform through k=12")


def check_updates():
    transitions = 0
    for m in range(6):
        star = [(0, i) for i in range(1, m + 1)]
        pairs = list(combinations(range(1, m + 1), 2))
        states = []
        for mask in range(1 << len(pairs)):
            old = star + [e for j, e in enumerate(pairs) if mask >> j & 1]
            states.append(basis(colorings(m + 1, old)))
        assert states[0] == initial(m)
        for mask, state in enumerate(states):
            for j, (u, v) in enumerate(pairs):
                assert insert(state, u, v) == states[mask | (1 << j)]
                transitions += 1
    print(f"Reference update agrees on {transitions} insertions through five neighbors")


def outside_edge(k, blocked):
    w, p, q = 2 * k + 1, 2 * k + 2, 2 * k + 3
    tests = [(i, i + 1) for i in range(1, 2 * k, 2)]
    old = [(0, i) for i in range(1, w + 1)]
    old.extend((i, i + 1) for i in range(2, 2 * k, 2))
    old.extend([(w, 1), (p, q), (p, 2 * k), (q, 2 * k), (q, 2 * k - 1)])
    old.extend((q, 2 * i) for i in range(1, k - 1))
    old.append((p, 1 if blocked else w))
    assert len(set(map(frozenset, old + tests))) == len(old + tests)
    return q + 1, old, tests


def check_outside_edge():
    for k in range(2, 13):
        spaces = []
        histograms = []
        for blocked in (False, True):
            n, old, tests = outside_edge(k, blocked)
            rows = list(colorings(n, old))
            space = basis(rows)
            assert len(space) == k + 3
            sign = -1 if blocked else 1
            assert any(row[-2] != row[0] for row in rows)
            for row in rows:
                sp = (row[-2] - row[0]) % 3
                sa = (row[1] - row[0]) % 3
                assert (sp * sa - sign * sp**2) % 3 == 0
            spaces.append(space)
            counts = Counter(sum((z[i] != z[j]) << p for p, (i, j) in enumerate(tests))
                             for z in rows)
            assert len(rows) == 6 * (2**(k - 1) + 2)
            histograms.append(counts)
            assert sum(1 for _ in colorings(n, old + tests)) == (0 if blocked else 6)
            if k <= 6:
                totals = []
                for subset in range(1 << k):
                    added = [e for j, e in enumerate(tests) if subset >> j & 1]
                    number = sum(1 for _ in colorings(n, old + added))
                    totals.append(number)
                    assert number == sum(c for p, c in counts.items() if p & subset == subset)
                if k == 2:
                    assert totals == [24, 12, 6, 0 if blocked else 6]
        assert spaces[0] == spaces[1]
        left, right = histograms
        for mask in range(1 << k):
            assert left[mask] - right[mask] == 6 * (-1)**(k - mask.bit_count())
        assert sum((left & right).values()) == 12
        for j in range(k):
            # Each entry in the projected histogram sums two extensions.
            for mask in range(1 << k):
                alt = mask ^ (1 << j)
                assert left[mask] + left[alt] == right[mask] + right[alt]
        if k in (2, 3, 6, 12):
            print(f"One outside edge, k={k}: equal spans of rank {k + 3},"
                  f" {len(rows)} histories per side, full counts 6 and 0")


def check_quadratic():
    trials = 0
    for k in range(2, 6):
        for blocked in (False, True):
            n, old, tests = outside_edge(k, blocked)
            rows = list(colorings(n, old))
            matrices = basis(tuple(a * b % 3 for a in row for b in row) for row in rows)
            states = []
            for v in (n - 2, n - 1):
                projected = contract(matrices, n, v)
                expected = basis(row[:-2] + (row[v],) for row in rows if row[v] != row[0])
                assert projected == expected
                states.append(projected)
            for mask in range(1 << k):
                added = [e for j, e in enumerate(tests) if mask >> j & 1]
                updated = list(states)
                for edge in added:
                    updated = [insert(state, *edge) for state in updated]
                assert any(updated) == any(colorings(n, old + added))
                trials += 1
    print(f"Quadratic contraction agrees on {trials} reset batches from k=2 to k=5")


def check_two_tests(m):
    # All graphs with m neighbors, the two outside vertices adjacent and
    # both proposed edges absent. Fix h=0 and the first neighbor to 1.
    p, q = m + 1, m + 2
    tests = [(1, 2), (3, 4)]
    optional = [e for e in combinations(range(1, q + 1), 2)
                if e not in tests and e != (p, q)]
    rows = [(0, 1) + tail + (a, b) for tail in product((1, 2), repeat=m - 1)
            for a, b in product(range(3), repeat=2) if a != b]

    def passing(i, j):
        return sum(1 << a for a, z in enumerate(rows) if z[i] != z[j])

    # Distinct populations suffice. Each mask represents all of its graphs.
    masks = {(1 << len(rows)) - 1}
    for i, j in optional:
        filt = passing(i, j)
        masks |= {old & filt for old in masks}
    first, second = (passing(i, j) for i, j in tests)
    checked = 0
    observations = {}
    for mask in masks - {0}:
        total = mask.bit_count()
        pop = [z for i, z in enumerate(rows) if mask >> i & 1]
        # All six renamings are affine, so one translation direction suffices.
        full = basis(pop + [(1,) * (q + 1)])
        key = (total, (mask & first).bit_count(), (mask & second).bit_count(), full)
        observations.setdefault(key, set()).add(bool(mask & first & second))
        # Recover each conditional projection from normalized rows plus
        # translation. Compare both single tests and their conjunction.
        predictions = [False] * 3
        for outside in (p, q):
            selected = [z[:p] + (z[outside],) for z in pop if z[outside]]
            if not selected:
                continue
            state = basis(selected + [(1,) * (p + 1)])
            a, b = (insert(state, *edge) for edge in tests)
            both = insert(a, *tests[1])
            assert both == insert(b, *tests[0])
            for i, answer in enumerate((a, b, both)):
                predictions[i] |= bool(answer)
        assert predictions == [bool(mask & filt) for filt in (first, second, first & second)]
        checked += 1
    least = min((6 * key[0] for key, outcomes in observations.items() if len(outcomes) > 1),
                default=None)
    print(f"Two tests, {m} neighbors, {1 << len(optional)} graphs:"
          f" least collision = {least}, split verified on {checked} nonempty populations")
    return least


def check_rotations(b):
    # Name the three colors by fixing ABC. This enumerates the orbits
    # under global relabeling exactly once.
    edges = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)]
    last = 3
    for j in range(b):
        hub = 4 + 7 * j
        edges.append((last, hub))
        for t in range(3):
            x, y = hub + 1 + t, hub + 4 + t
            edges.extend([(x, hub + 1 + (t + 1) % 3), (x, y), (y, hub)])
        last = hub
    n = 4 + 7 * b
    pool = set(colorings(n, edges, (0, 1, 2)))
    assert not any(colorings(n, edges + [(2, 3)], (0, 1, 2)))
    assert len(pool) == 24**b
    degree = 3**b
    assert comb(len(pool), degree) % 3 == pow(8, b, 3)
    assert all(comb(len(pool), i) % 3 == 0 for i in range(1, degree))
    num = 0
    while pool:
        row = next(iter(pool))
        orbit = set()
        for shifts in product(range(3), repeat=b):
            other = list(row)
            for j, step in enumerate(shifts):
                for block in (5 + 7 * j, 8 + 7 * j):
                    for t in range(3):
                        other[block + t] = row[block + (t + step) % 3]
            orbit.add(tuple(other))
        assert len(orbit) == degree and orbit <= pool
        pool.difference_update(orbit)
        num += 1
    assert num == 8**b
    print(f"b={b}: {24**b} histories up to color names, {num} orbits of size {degree}")


def check_invariants():
    # The orbit sums span all invariant multilinear functions.
    trials = 0
    for lengths in [(1, 1, 1, 1), (2, 4), (1, 2, 3), (3, 3), (5, 2), (8,), (9,), (6, 3)]:
        perm = []
        point_orbits = []
        for size in lengths:
            start = len(perm)
            perm.extend(start + (i + 1) % size for i in range(size))
            point_orbits.append(((1 << size) - 1) << start)
        stable = [sum(x for i, x in enumerate(point_orbits) if mask >> i & 1)
                  for mask in range(1 << len(lengths))]
        remaining = set(range(1 << len(perm)))
        monomials = []
        while remaining:
            s = next(iter(remaining))
            orbit = set()
            while s not in orbit:
                orbit.add(s)
                s = sum(1 << j for i, j in enumerate(perm) if s >> i & 1)
            remaining.difference_update(orbit)
            monomials.append((s.bit_count(), orbit))
        for p in (2, 3, 5):
            for x, y in combinations(stable, 2):
                direct = min(d for d, group in monomials
                             if sum(int(z & x == z) - int(z & y == z) for z in group) % p)
                choices = []
                for block in point_orbits:
                    if block & (x ^ y):
                        power = 1
                        while block.bit_count() % (power * p) == 0:
                            power *= p
                        choices.append(power)
                assert direct == min(choices)
                trials += 1
    print(f"Minimum invariant degree agrees on {trials} comparisons over F2, F3 and F5")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_counts()
    check_matching()
    check_updates()
    check_outside_edge()
    check_quadratic()
    assert check_two_tests(4) is None
    assert check_two_tests(5) == 24
    for b in range(1, 4):
        check_rotations(b)
    check_invariants()
