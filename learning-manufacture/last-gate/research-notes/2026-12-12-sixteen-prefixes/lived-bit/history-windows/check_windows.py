"""Reproduce the finite checks for history_windows.py. Standard library only."""
from collections import Counter, defaultdict
from itertools import chain, combinations, combinations_with_replacement, product
from random import Random

from history_windows import compile_formula, orientations, replay, small_windows, volume


def raw_covers(inst):
    """Enumerate covers after deletion using only the actual sets.

    No formula, window counts, bit equality or sign information enters the
    search. Unit propagation follows the raw port constraints. At a
    branch the first undecided lesson is tried both ways.
    """
    lessons = tuple(chain.from_iterable(inst.pairs)) + inst.reporters
    n = len(lessons)
    ports = {p: [] for p in inst.universe}
    for i, support in enumerate(lessons):
        for p in support:
            ports[p].append(i)
    by_lesson = [tuple(ports[p] for p in s) for s in lessons]
    state = [None] * n
    history = []

    def apply(i, bit):
        todo = [(i, bit)]
        while todo:
            k, val = todo.pop()
            if state[k] is not None:
                if state[k] != val:
                    return False
                continue
            history.append(k)
            state[k] = val
            for row in by_lesson[k]:
                count = sum(state[j] == 1 for j in row)
                free = [j for j in row if state[j] is None]
                if count > 1 or (not free and not count):
                    return False
                if count:
                    todo.extend((j, 0) for j in free)
                elif len(free) == 1:
                    todo.append((free[0], 1))
        return True

    def search():
        if len(history) == n:
            assert state[-2:] == [0, 0]
            assert all(state[i] + state[i + 1] == 1 for i in range(0, n - 2, 2))
            yield tuple(state[1:-2:2])
            return
        j = state.index(None)
        base = len(history)
        for val in (0, 1):
            if apply(j, val):
                yield from search()
            while len(history) > base:
                state[history.pop()] = None

    for row in ports.values():
        if len(row) == 1 and not apply(row[0], 1):
            return
    yield from search()


def models(n, clauses):
    for bits in product((0, 1), repeat=n):
        if all(any(bits[abs(lit) - 1] == (lit > 0) for lit in c) for c in clauses):
            yield bits


def check_formula(n, clauses, marked):
    inst = compile_formula(n, clauses, marked)
    g = (len(inst.pairs) - 1) // 3
    assert len(inst.universe) == 2 + 7 * g
    ref = inst.reference(0)
    assert len(set(ref)) == len(ref)
    assert all(1 <= len(s) <= 3 for s in ref)
    deg = Counter(p for s in ref for p in s)
    assert max(deg.values()) <= 3
    assert all(sum(deg[p] == 3 for p in s) <= 1 for s in ref)
    pairs = Counter(frozenset(pair) for s in ref for pair in combinations(s, 2))
    assert max(pairs.values()) == 1
    assert inst.reference(1) == (ref[1], ref[0]) + ref[2:]
    assert replay(ref[:4])[0] == replay(inst.reference(1)[:4])[0]
    # First pair of every wire's own three-copy group measures its value.
    indicator_wires = list(chain.from_iterable(inst.selectors))
    wire_count = len(set(inst.wires))
    for b in (0, 1):
        order = inst.reference(b)
        full, gains = replay(order)
        assert full == inst.universe and gains[-1] == 1
        assert replay(order[:-1])[0] == inst.universe - inst.last
        # A real, readily generated failed attempt in the canonical block order.
        failed = inst.repaired_order((b,) + (0,) * len(inst.wires))
        state, steps = replay(failed)
        assert state == inst.universe - inst.last
        assert all(steps[:-2:2]) and not any(steps[1:-2:2])
        assert volume(steps[2:-2], (3,) * g) == (7,) * (g - 2) + (6, 6)
        failed_readings = steps[2:-2:6]
        assert len(failed_readings) == g
        assert failed_readings[:wire_count] == (2,) * wire_count

    actual = []
    lengths = (1,) + (1, 2) * g
    seen = set()
    for bits in raw_covers(inst):
        full, steps = replay(inst.repaired_order(bits))
        assert full == inst.universe and steps[-2:] == (0, 0)
        assert all(steps[:-2:2]) and not any(steps[1:-2:2])
        assert volume(steps[2:-2], (3,) * g) == (7,) * g
        wire = dict(zip(inst.wires, bits[1:]))
        assert all(wire[v] == x for v, x in zip(inst.wires, bits[1:]))
        assert wire[inst.switch] == 1
        readings = steps[2:-2:6]
        assert len(readings) == g and set(readings) <= {2, 3}
        for v in wire:
            assert readings[v - 1] == 2 + wire[v]
        test_wires = [inst.switch] + indicator_wires
        assert sum(readings[v-1] != failed_readings[v-1] for v in test_wires) == n + 1
        assert sum(a != b for a, b in zip(readings, failed_readings)) >= n + 1
        assignment = tuple(wire[pos] for _, pos in inst.selectors)
        assert bits[0] == assignment[marked - 1]
        actual.append(assignment)

        # Give the solver only the first gains and the public totals. In this
        # construction the wire triples determine every bit, even the opening.
        assert readings not in seen
        seen.add(readings)
        fine = (2,) + tuple(chain.from_iterable((a, 7 - a) for a in readings))
        assert fine == volume(steps[:-2], lengths)
        for b in (0, 1):
            decoded = small_windows(inst.pairs, inst.universe, lengths, fine, {0: b})
            assert decoded == (bits if bits[0] == b else None)
    assert sorted(actual) == list(models(n, clauses))
    return ''.join(str(v) for v in sorted({x[marked - 1] for x in actual})) or '-', len(actual)


def random_windows():
    rng = Random(6664)
    total = yes = no = 0
    for _ in range(1400):
        n = rng.randrange(1, 8)
        m = rng.randrange(1, 7)
        target = frozenset(range(n + m))
        def support(i):
            return frozenset([i] + rng.sample(range(n, n + m), rng.randint(0, min(m, 3))))
        pairs = [(support(i), support(i)) for i in range(n)]
        lengths = []
        while sum(lengths) < n:
            lengths.append(rng.randint(1, min(n - sum(lengths), 2)))
        live, tests = {}, set()
        for bits in product((0, 1), repeat=n):
            full, sizes = replay(orientations(pairs, bits))
            expected = tuple(len(pairs[i][bit]) for i, bit in enumerate(bits))
            gains = volume(tuple(chain.from_iterable((a, 0) for a in expected)), lengths)
            tests.add(gains)
            if full == target and tuple(sizes[::2]) == expected:
                live.setdefault(gains, set()).add(bits)
        tests.add(tuple(2 * k for k in lengths))
        for gains in tests:
            found = small_windows(pairs, target, lengths, gains)
            if gains in live:
                assert found in live[gains]
                assert len(live[gains]) & (len(live[gains]) - 1) == 0
                for bit in (0, 1):
                    pinned = small_windows(pairs, target, lengths, gains, {0: bit})
                    options = {x for x in live[gains] if x[0] == bit}
                    assert (pinned in options) if options else (pinned is None)
                yes += 1
            else:
                assert found is None
                no += 1
            total += 1
    print("Random small windows:", total, "profiles,", yes, "possible,", no, "impossible.")


def four_ports(pair_count, width, profiles):
    """Compare with exact covers on four ports, without assuming private pivots."""
    target = frozenset(range(4))
    supports = [frozenset(s) for k in range(1, width + 1) for s in combinations(range(4), k)]
    # Swapping alternatives only complements that coordinate. Keep equal
    # alternatives as distinct choices and retain all orders between pairs.
    choices = [(a, b) for a, b in combinations_with_replacement(supports, 2) if a & b]
    counts = Counter()
    for pairs in product(choices, repeat=pair_count):
        truth = defaultdict(set)
        for word in product((0, 1), repeat=pair_count):
            selected = [pair[bit] for pair, bit in zip(pairs, word)]
            sizes = tuple(map(len, selected))
            if sum(sizes) != len(target) or frozenset.union(*selected) != target:
                continue
            for lengths in profiles:
                offset = 0
                gains = []
                for length in lengths:
                    gains.append(sum(sizes[offset:offset + length]))
                    offset += length
                assert offset == pair_count and tuple(gains) in profiles[lengths]
                truth[lengths, tuple(gains)].add(word)

        for lengths, totals in profiles.items():
            for gains in totals:
                expected = truth[lengths, gains]
                counts[len(expected)] += 1
                found = small_windows(pairs, target, lengths, gains)
                if not expected:
                    assert found is None
                    continue
                assert found in expected
                assert len(expected) & (len(expected) - 1) == 0
                for bit in (0, 1):
                    options = {word for word in expected if word[-1] == bit}
                    pinned = small_windows(pairs, target, lengths, gains, {pair_count - 1: bit})
                    assert (pinned in options) if options else (pinned is None)
    return counts


def check_four_ports():
    # Each group gains at least its length, and the gains sum to four.
    two = four_ports(2, 4, {(1, 1): [(1, 3), (2, 2), (3, 1)], (2,): [(4,)]})
    three = four_ports(3, 2, {
        (1, 1, 1): [(1, 1, 2), (1, 2, 1), (2, 1, 1)],
        (1, 2): [(1, 3), (2, 2)],
        (2, 1): [(3, 1), (2, 2)],
    })
    assert two == {0: 32640, 1: 2788, 2: 644, 4: 28}
    assert three == {0: 263224, 1: 5544, 2: 4908, 4: 1344, 8: 108}
    print("Four ports, two pairs (solutions, cases):", sorted(two.items()))
    print("Four ports, three pairs (solutions, cases):", sorted(three.items()))
    print("Four-port profiles checked:", two.total() + three.total())


def exhaustive():
    clauses = [tuple(s * i for i, s in enumerate(signs, 1) if s)
               for signs in product((-1, 0, 1), repeat=3)]
    tally = Counter()
    covers = 0
    for k in range(4):
        for formula in combinations(clauses, k):
            for mark in range(1, 4):
                outcome, count = check_formula(3, formula, mark)
                tally[outcome] += 1
                covers += count
        print("Through", k, "clauses:", sum(tally.values()), "marked cases.")
    assert tally == Counter({'-': 1353, '0': 1425, '1': 1425, '01': 5709})
    print("Feasible first bits:", sorted(tally.items()))
    assert covers == 27840
    print("Full writer sets in bijection with assignments:", covers)
    print("Refined records decoded with both opening pins:", covers)
    print("First readings differ from the one-hole trial in at least n + 1 groups for every cover.")


def local_obstruction():
    # Three choices realize all three words of weight one. A nonempty
    # affine binary space cannot have exactly three members.
    pairs = [(frozenset([j, j+3]), frozenset([j, j+3, 6])) for j in range(3)]
    def accepted(bits):
        final, sizes = replay(orientations(pairs, bits))
        return len(final) == 7 and all(sizes[::2]) and not any(sizes[1::2])
    words = [x for x in product((0, 1), repeat=3) if accepted(x)]
    assert words == [(0, 0, 1), (0, 1, 0), (1, 0, 0)]
    print("Three-pair local obstruction:", words)


def simple():
    print("Control formulas with a common public seven-port gain profile")
    for clause in [(-1,), (1,)]:
        inst = compile_formula(1, [clause], 1)
        result = check_formula(1, [clause], 1)
        print("Unit", clause, "ports", len(inst.universe), "groups", len(inst.wires) // 3,
              "feasible first bit", result[0])
    for formula in [[], [()], [(1, 1, -2)], [(-1, -1, -1)], [(1,), (1,)], [(1,), (-1,)]]:
        check_formula(2, formula, 1)
    print("Empty, repeated, and contradictory controls passed.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active")
    local_obstruction()
    simple()
    random_windows()
    check_four_ports()
    exhaustive()
    print("All checks passed.")
