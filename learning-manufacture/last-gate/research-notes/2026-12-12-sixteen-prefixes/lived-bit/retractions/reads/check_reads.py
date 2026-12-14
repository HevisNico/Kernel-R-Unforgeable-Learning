"""Check the ordered supports, including ALL auxiliary answers and all inputs."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

from wiring import compile_order

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'safe-deletion'))
from safe_deletion import Recording


def propagate(order, pins):
    """Use only the post-loss ports and the proposed pins. Unknown is an error.

    Every exact cover must extend every forced bit, by induction. When all
    bits are assigned the final check gives uniqueness under the pins.
    """
    lessons = order[:-1]
    incident = {p: [] for t in order for p in t}
    for i, t in enumerate(lessons):
        for p in t:
            incident[p].append(i)
    queue = list(pins)
    queue.extend((row[0], 1) for row in incident.values() if len(row) == 1)
    bits = [-1]*len(lessons)
    while queue:
        i, value = queue.pop()
        if bits[i] >= 0:
            if bits[i] != value:
                return None
            continue
        bits[i] = value
        for p in lessons[i]:
            used = sum(bits[j] == 1 for j in incident[p])
            free = [j for j in incident[p] if bits[j] == -1]
            if used > 1 or (not used and not free):
                return None
            if used:
                queue.extend((j, 0) for j in free)
            elif len(free) == 1:
                queue.append((free[0], 1))
    assert -1 not in bits, 'Undecided by propagation'
    assert all(sum(bits[i] for i in row) == 1 for row in incident.values())
    return frozenset(i for i, used in enumerate(bits) if used)


def check(n, circuit, oracle, seed):
    family = compile_order(n, circuit, seed)
    assert Counter(j for j, _ in family.changes.values()) == {j: 9 for j in range(n)}
    counts = Counter()
    seen = {}
    tested = 0
    for x in product(range(3), repeat=n):
        order = family.order(x)
        record = Recording(order)
        assert record.conflict()
        assert all(len(s) == 2 for s in record.writers[:-1])
        assert set(record.blocked) == {order[p] for p in family.labels}
        incidence = Counter(v for s in record.blocked for v in s)
        for t in record.blocked:
            hits = sum(incidence[v]-1 for v in t)
            assert hits == 0 or (hits == 1 and len(t) == 2)
        for pos, t in enumerate(order):
            if pos not in family.changes:
                assert t == family.base[pos]
            else:
                index, _ = family.changes[pos]
                assert seen.setdefault((pos, x[index]), t) == t
                assert len(family.base[pos] & t) == 1 + (x[index] == 0)
        # Cover the four cases. Any repair either uses a switch or none.
        assert propagate(order, [(p, 0) for p in family.switches]) is None
        solutions = [propagate(order, [(p, 1)]) for p in family.switches]
        value = oracle(*x) % 3
        assert [j for j, w in enumerate(solutions) if w is not None] == [value]
        w = solutions[value]
        assert [i for i, p in enumerate(family.switches) if p in w] == [value]
        for pos, label in family.labels.items():
            assert label != value or pos in w
            tested += 1
        counts[value] += 1
    assert len(seen) == 3*len(family.changes)
    print(f'{n} trits, seed {seed}, {len(order)} lessons, {len(family.changes)} varying')
    print('  unique repairs by branch', [counts[i] for i in range(3)],
          'blocked answers checked', tested)
    return tested


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    tested = check(1, [], lambda a: a, 87)
    tested += check(2, [('*', 0, 1)], lambda a, b: a*b, 4)
    gates = [('+', 0, 1), ('+', 1, 2), ('*', 3, 4), ('*', 0, 2), ('+', 5, 6)]
    for seed in (87, 12):
        tested += check(3, gates, lambda a, b, c: (a+b)*(b+c)+a*c, seed)
    print('All checks passed for', tested, 'blocked answers.')


if __name__ == '__main__':
    main()
