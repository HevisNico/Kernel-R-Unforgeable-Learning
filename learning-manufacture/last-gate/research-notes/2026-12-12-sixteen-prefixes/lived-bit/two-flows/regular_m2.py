"""Build and check regular one-cell M2 instances. Python 3.10+, standard library.

The exact search can take exponential time. Use --all for the larger suite,
--raw to skip the zero-block shortcut, or --example to print one JSON instance.
"""
import argparse
import json
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product

ZERO = (
    ((7, 8), (3, 5), (2, 6)),
    ((0, 6), (8, 4), (5, 7)),
    ((2, 1), (3, 8), (5, 4)),
    ((1, 6), (7, 4), (3, 0)),
)


def sums(groups, mask):
    return [[((mask >> i) & 1) + ((mask >> j) & 1) for i, j in row] for row in groups]


@lru_cache(None)
def forces_zero(groups):
    return not any(
        all(row[0] <= 1 and len(set(row)) == 1 for row in sums(groups, mask))
        for mask in range(1, 512)
    )


def verify_zero():
    survivors = []
    for mask in range(512):
        if all(len({v % 2 for v in row}) == 1 for row in sums(ZERO, mask)):
            survivors.append([i for i in range(9) if (mask >> i) & 1])
    assert forces_zero(ZERO)
    assert survivors == [[], [0, 2, 3, 4, 7], [1, 5, 6, 8], list(range(9))]
    print("Nine-vertex block, supports modulo two", survivors)


def compile_graph(n, formula, marked, trace=None):
    """Use one vertex per occurrence. The first pair of the last group is (true, false)."""
    assert 1 <= marked <= n
    equations = [(i, -i, 't') for i in range(1, n + 1)]
    for j, clause in enumerate(formula):
        assert len(clause) == 3 and all(1 <= abs(lit) <= n for lit in clause)
        w = [('w', j, k) for k in range(3)]
        u = ('u', j)
        equations.extend([(w[0], w[1], u), (u, w[2], 't')])
        equations.extend((w[k], ('r', j, k), lit) for k, lit in enumerate(clause))

    copies = defaultdict(list)
    zeros, groups = [], []
    count = 0

    def vertex(name=None):
        nonlocal count
        index = count
        count += 1
        (zeros if name is None else copies[name]).append(index)
        return index

    for x, y, z in equations:
        for _ in range(3):
            groups.append(((vertex(x), vertex(y)), (vertex(z), vertex()), (vertex(z), vertex())))
    deleted = tuple((vertex(marked), vertex(-marked)) for _ in range(3))
    for ids in copies.values():
        assert len(ids) % 3 == 0
        for offset in (0, 1):
            order = ids[offset:] + ids[:offset]
            for i in range(0, len(ids), 3):
                groups.append(tuple((v, vertex()) for v in order[i:i + 3]))
    assert len(zeros) % 3 == 0
    for i in range(0, len(zeros), 3):
        block = zeros[i:i + 3] + list(range(count, count + 6))
        count += 6
        groups.extend(tuple((block[u], block[v]) for u, v in row) for row in ZERO)
    if trace is not None:
        trace.update(copies)
    return groups + [deleted]


def lessons(groups):
    """Port 3*j+k is edge k of group j. Vertex lessons precede group lessons."""
    size = len(groups)
    supports = [[] for _ in range(3 * size)]
    for j, row in enumerate(groups):
        assert len(row) == 3 and len(set(sum(row, ()))) == 6
        for k, (u, v) in enumerate(row):
            assert 0 <= u < 2 * size and 0 <= v < 2 * size and u != v
            for i in (u, v, 2 * size + j):
                supports[i].append(3 * j + k)
    assert all(len(t) == 3 and len(set(t)) == 3 for t in supports)
    pairs = {p for t in supports for p in combinations(sorted(t), 2)}
    assert len(pairs) == 3 * len(supports)
    assert set(Counter(x for t in supports for x in t).values()) == {3}
    return supports


def replay(supports, order):
    ports, writers = set(), []
    for i in order:
        if ports.isdisjoint(supports[i]):
            ports.update(supports[i])
            writers.append(i)
    return ports, writers


def history(supports):
    size = len(supports) // 3
    return list(range(2 * size, 3 * size - 1)) + list(range(2 * size)) + [3 * size - 1]


def possible(groups, raw=False):
    """Search the edge triples without a variable map or supplied zero assignments."""
    size = len(groups)
    rows = [sum(t, ()) for t in groups]
    incidence = [[] for _ in range(2 * size)]
    for i, row in enumerate(rows):
        for v in row:
            incidence[v].append(i)

    # Every shortcut is checked by exhaustive enumeration of a nine-vertex subproblem.
    forced = {}
    if not raw:
        for i in range(size - 3):
            ids = sorted(set(sum(rows[i:i + 4], ())))
            if len(ids) != 9 or any(v in forced for v in ids):
                continue
            renumber = {v: k for k, v in enumerate(ids)}
            block = tuple(tuple((renumber[a], renumber[b]) for a, b in t)
                          for t in groups[i:i + 4])
            if forces_zero(block):
                forced.update(dict.fromkeys(ids, 0))

    def visit(assigned, pending):
        while pending:
            j = pending.pop()
            row, pairs = rows[j], groups[j]
            # Either all endpoints vanish or all three pairs are complementary.
            active = j == size - 1 or any(assigned.get(v) == 1 for v in row)
            inactive = any(assigned.get(u) == assigned.get(v) == 0 for u, v in pairs)
            if active and inactive:
                return False
            if not (active or inactive):
                continue
            for u, v in pairs:
                if active and u not in assigned and v not in assigned:
                    continue
                if active and u in assigned and v in assigned and assigned[u] + assigned[v] != 1:
                    return False
                for a, b in ((u, v), (v, u)):
                    if a not in assigned:
                        assigned[a] = 0 if inactive else 1 - assigned[b]
                        pending.update(incidence[a])
        if len(assigned) == 2 * size:
            selected = {i for i, x in assigned.items() if x}
            selected.update(2 * size + j for j, row in enumerate(rows)
                            if not selected.intersection(row))
            assert 3 * size - 1 not in selected
            first = next(u for u in groups[-1][0] if u in selected)
            order = [first] + sorted(selected - {first}) + sorted(set(range(3 * size - 1)) - selected)
            end, writers = replay(lessons(groups), order)
            assert len(end) == 3 * size and set(writers) == selected
            return True
        v = next(i for i in range(2 * size) if i not in assigned)
        return any(visit({**assigned, v: x}, set(incidence[v])) for x in (0, 1))

    u, v = groups[-1][0]
    return {b for b in (0, 1) if forced.get(u, b) == b and forced.get(v, 1 - b) == 1 - b
            and visit({**forced, u: b, v: 1 - b}, set(range(size)))}


def check_formula(n, formula, marked, raw):
    groups = compile_graph(n, formula, marked)
    supports = lessons(groups)
    order = history(supports)
    assert sorted(order) == list(range(len(supports)))
    end, writers = replay(supports, order)
    assert len(end) == len(supports) and writers == list(range(2 * len(groups), len(supports)))
    assert end - replay(supports, order[:-1])[0] == set(supports[-1])
    expected = {bits[marked - 1] for bits in product((0, 1), repeat=n)
                if all(any(bits[abs(lit) - 1] == (lit > 0) for lit in c) for c in formula)}
    actual = possible(groups, raw)
    assert actual == expected, (formula, marked, actual, expected)
    return ''.join(map(str, sorted(actual))) or '-'


def pinned_fractional(n, formula, marked):
    """Check half-integral witnesses for both openings, using doubled weights."""
    assert all(len(set(map(abs, c))) == 3 for c in formula)
    trace = {}
    groups = compile_graph(n, formula, marked, trace)
    supports = lessons(groups)
    for bit in (0, 1):
        values = {'t': 2}
        for i in range(1, n + 1):
            values[i] = 2 * bit if i == marked else 1
            values[-i] = 2 - values[i]
        for j, clause in enumerate(formula):
            pair = [k for k, lit in enumerate(clause) if abs(lit) != marked][:2]
            for k, lit in enumerate(clause):
                values['w', j, k] = int(k in pair)
                values['r', j, k] = values[lit] - int(k in pair)
            values['u', j] = values['w', j, 0] + values['w', j, 1]
        weights = [0] * len(supports)
        for name, ids in trace.items():
            for i in ids:
                weights[i] = values[name]
        for j, row in enumerate(groups):
            u, v = row[0]
            weights[2 * len(groups) + j] = 2 - weights[u] - weights[v]
        assert set(weights) <= {0, 1, 2} and weights[-1] == 0
        assert [weights[i] for i in groups[-1][0]] == [2 * bit, 2 - 2 * bit]
        charges = Counter()
        for i, row in enumerate(supports):
            for port in row:
                charges[port] += weights[i]
        assert set(charges.values()) == {2}


def forced_example(lit):
    return [(lit, 2 * a, 3 * b) for a, b in product((-1, 1), repeat=2)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--all', action='store_true', help='use up to three distinct clauses')
    parser.add_argument('--raw', action='store_true', help='skip zero-block preprocessing')
    parser.add_argument('--example', action='store_true', help='print a small instance as JSON')
    args = parser.parse_args()
    if args.example:
        groups = compile_graph(3, forced_example(1), 1)
        supports = lessons(groups)
        print(json.dumps(dict(lessons=supports, history=history(supports),
                              port=supports[-1][0], candidates=groups[-1][0])))
        return
    verify_zero()
    tally = Counter()
    clauses = []
    for signs in product((-1, 0, 1), repeat=3):
        c = [i * s for i, s in enumerate(signs, 1) if s]
        if c:
            clauses.append(tuple((c * 3)[:3]))
    limit = 3 if args.all else 1
    for k in range(limit + 1):
        for formula in combinations(clauses, k):
            for x in (1, 2, 3):
                tally[check_formula(3, formula, x, args.raw)] += 1
    for formula in (((1, 1, 1), (-1, -1, -1)), ((1, 2, 3), (-1, 2, 3), (-2, -2, -2)), ((1, 1, -1),)):
        for x in (1, 2, 3):
            tally[check_formula(3, formula, x, args.raw)] += 1
    print(sum(tally.values()), "marked cases checked, feasible values", dict(tally))
    for lit in (1, -1):
        formula = forced_example(lit)
        pinned_fractional(3, formula, 1)
        assert check_formula(3, formula, 1, args.raw) == str(int(lit > 0))
    print("Two extra forced cases, both half-integral openings verified for each.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O.")
    main()
