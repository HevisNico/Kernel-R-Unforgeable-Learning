"""Public counts in M2 repair. Python 3.10+, standard library.

A pair lists the two supports in orientation order 0,1. The two supports
of a pair intersect. Its first lesson must write and the other must stall.
The target is full. A window gives only the number of newly occupied ports.
"""
from collections import defaultdict, deque
from dataclasses import dataclass
from itertools import product


def replay(sequence):
    """Literal M2 simulation independent of all exact-cover calculations."""
    occupied = set()
    sizes = []
    for lesson in sequence:
        if occupied.isdisjoint(lesson):
            occupied.update(lesson)
            sizes.append(len(lesson))
        else:
            sizes.append(0)
    return frozenset(occupied), tuple(sizes)


def orientations(pairs, bits):
    assert len(pairs) == len(bits)
    for pair, bit in zip(pairs, bits):
        yield pair[bit]
        yield pair[1 - bit]


def volume(sizes, lengths):
    i = 0
    totals = []
    for length in lengths:
        totals.append(sum(sizes[i:i + 2 * length]))
        i += 2 * length
    assert i == len(sizes)
    return tuple(totals)


def small_windows(pairs, universe, lengths, gains, pins=None):
    """Return one orientation vector with the requested gains, or None.

    Supports may have arbitrary positive sizes. The only required overlap
    is within each pair. Use nonempty frozensets within the target. Fixed
    nonempty lessons that must stall after the full cover can be omitted.
    """
    pins = {} if pins is None else pins
    assert all(0 <= i < len(pairs) and b in (0, 1) for i, b in pins.items())
    assert len(lengths) == len(gains) and sum(lengths) == len(pairs)
    assert all(len(p) == 2 and p[0] & p[1] for p in pairs)
    assert all(s <= universe for pair in pairs for s in pair)
    groups = []
    start = 0
    for length, gain in zip(lengths, gains):
        assert length in (1, 2)
        ordered = range(start, start + length)
        varying = []
        for i in ordered:
            a, b = pairs[i]
            if len(a) == len(b):
                gain -= len(a)
                groups.append([({i: 0}, a), ({i: 1}, b)])
            else:
                varying.append(i)
        start += length
        if not varying:
            if gain != 0:
                return None
            continue
        options = []
        for bits in product((0, 1), repeat=len(varying)):
            assignment = dict(zip(varying, bits))
            chosen = [pairs[i][bit] for i, bit in assignment.items()]
            union = frozenset.union(*chosen)
            if sum(map(len, chosen)) == gain == len(union):
                options.append((assignment, union))
        if not options:
            return None
        assert len(options) <= 2
        groups.append(options)

    # Restrict before any propagation. An orientation is local to one group.
    for j, g in enumerate(groups):
        groups[j] = [(a, s) for a, s in g if all(pins.get(i, b) == b for i, b in a.items())]
        if not groups[j]:
            return None
    # Each group has one or two alternatives of identical cardinality.
    if sum(len(g[0][1]) for g in groups) != len(universe):
        return None
    candidates = {port: set() for port in universe}
    allowed = []
    for j, g in enumerate(groups):
        allowed.append(set(range(len(g))))
        for side, (_, support) in enumerate(g):
            for port in support:
                candidates[port].add((j, side))

    todo = deque((j, 0) for j, g in enumerate(groups) if len(g) == 1)
    for choices in candidates.values():
        if not choices:
            return None
        if len(choices) == 1:
            todo.append(next(iter(choices)))
    fixed = {}

    def forbid(j, side):
        if side not in allowed[j]:
            return True
        allowed[j].remove(side)
        for port in groups[j][side][1]:
            options = candidates[port]
            options.remove((j, side))
            if port in uncovered:
                if not options:
                    return False
                if len(options) == 1:
                    todo.append(next(iter(options)))
        if not allowed[j]:
            return False
        todo.append((j, next(iter(allowed[j]))))
        return True

    uncovered = set(universe)
    while todo:
        j, side = todo.popleft()
        if j in fixed:
            if fixed[j] != side:
                return None
            continue
        if side not in allowed[j]:
            return None
        support = groups[j][side][1]
        if not support <= uncovered:
            return None
        fixed[j] = side
        uncovered.difference_update(support)
        for other in list(allowed[j] - {side}):
            if not forbid(j, other):
                return None
        for port in support:
            for k, alt in list(candidates[port]):
                if k != j and not forbid(k, alt):
                    return None

    # Double counting forces exactly two incidences per uncovered port.
    graph = defaultdict(list)
    for port in uncovered:
        assert len(candidates[port]) == 2
        (j, a), (k, b) = candidates[port]
        parity = 1 ^ a ^ b
        graph[j].append((k, parity))
        graph[k].append((j, parity))
    for root in range(len(groups)):
        if root in fixed:
            continue
        fixed[root] = 0
        stack = [root]
        while stack:
            j = stack.pop()
            for k, parity in graph[j]:
                bit = fixed[j] ^ parity
                if k in fixed:
                    if fixed[k] != bit:
                        return None
                else:
                    fixed[k] = bit
                    stack.append(k)
    answer = {}
    for j, side in fixed.items():
        answer.update(groups[j][side][0])
    result = tuple(answer[i] for i in range(len(pairs)))
    end, sizes = replay(orientations(pairs, result))
    assert end == universe and volume(sizes, lengths) == tuple(gains)
    assert all(sizes[::2]) and not any(sizes[1::2])
    return result


@dataclass
class Instance:
    pairs: tuple
    reporters: tuple
    last: frozenset
    universe: frozenset
    wires: tuple
    rows: tuple
    selectors: tuple
    switch: int

    def reference(self, bit):
        first = tuple(orientations(self.pairs[:1], (bit,)))
        core = tuple(orientations(self.pairs[1:], (0,) * len(self.wires)))
        return first + self.reporters + core + (self.last,)

    def repaired_order(self, bits):
        return tuple(orientations(self.pairs, bits)) + self.reporters


def compile_formula(n, clauses, marked, *, switch_triples=0):
    """Build the repair task, optionally repeating the switch tautology."""
    assert switch_triples >= 0
    clauses = tuple(map(tuple, clauses))
    assert 1 <= marked <= n
    assert all(len(c) <= 3 and all(1 <= abs(z) <= n for z in c) for c in clauses)
    variables = []

    def fresh():
        variables.append(len(variables) + 1)
        return variables[-1]

    t = fresh()
    selectors = tuple((fresh(), fresh()) for _ in range(n))
    rows = [(lo, hi, -t) for lo, hi in selectors]
    for clause in clauses:
        winners = [fresh() for _ in clause]
        if len(clause) <= 2:
            rows.append(tuple(winners) + (-t,))
        else:
            aux = fresh()
            rows.append((winners[0], aux, -t))
            rows.append((winners[1], winners[2], -aux))
        for i, w in enumerate(winners):
            # Require the selected literal to be true and all earlier ones false.
            for j in range(i + 1):
                literal = clause[j]
                required = int((literal > 0) == (i == j))
                indicator = selectors[abs(literal) - 1][required]
                rows.append((w, fresh(), -indicator))

    # Each copy has a private pivot and one contact of a cyclic equality
    # constraint on each rail. It carries at most one extra port on one rail.
    slots = []
    by_wire = defaultdict(list)

    def slot(wire, extra=None, sign=1):
        i = len(slots)
        by_wire[wire].append(i)
        slots.append((wire, extra, sign))

    for v in variables:
        # Tautology on one wire with a spacer. Every wire also has a real
        # occurrence, so the two rails at the tautology share only its port.
        slot(v, ('taut', v), 1)
        slot(v)
        slot(v, ('taut', v), 0)
    for k, row in enumerate(rows):
        for literal in row:
            slot(abs(literal), ('row', k), int(literal > 0))
        for _ in range(3 - len(row)):
            slot(t)
    # Keep the original readout and final switch groups last. Each extra
    # group has a fresh port, but all its copies belong to the same cycle.
    for k in range(switch_triples):
        slot(t, ('padding', k), 1)
        slot(t)
        slot(t, ('padding', k), 0)
    for b in (0, 1):
        slot(selectors[marked - 1][b], ('read', b))
    slot(t)
    slot(t, ('last',))
    slot(t)
    slot(t)
    assert len(slots) % 3 == 0
    previous = {}
    for cycle in by_wire.values():
        assert len(cycle) >= 4
        previous.update(zip(cycle, cycle[-1:] + cycle[:-1]))

    def opening(b):
        return frozenset([('start',), ('read', 1 - b)])

    pairs = [(opening(0), opening(1))]
    for i, (_, extra, sign) in enumerate(slots):
        rails = [{('pivot', i), ('eq', previous[i])}, {('pivot', i), ('eq', i)}]
        if extra is not None:
            rails[sign].add(extra)
        pairs.append(tuple(map(frozenset, rails)))
    reporters = tuple(frozenset([('read', b)]) for b in (0, 1))
    last = frozenset([('last',)])
    universe = frozenset.union(*(lesson for pair in pairs for lesson in pair))
    return Instance(tuple(pairs), reporters, last, universe, tuple(x[0] for x in slots),
                    tuple(rows), selectors, t)
