"""Integration with the original one-hole construction. The pruning oracle uses enumeration."""

from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path

from check_deletion import check_shape
from safe_deletion import Recording, repairable, split_blocked, split_writers

# Load the adjacent experiment by path so the test works from any directory.
spec = spec_from_file_location("one_hole", Path(__file__).resolve().parents[1] / "check.py")
one_hole = module_from_spec(spec)
spec.loader.exec_module(one_hole)


def check_cover(record, cover):
    assert record.last not in cover
    assert sum(map(len, cover)) == len(record.ports)
    assert frozenset().union(*cover) == record.ports


def check_lifts(source, solutions):
    """Check all forward lifts on this family. The small test enumerates both directions."""
    a, copies = split_blocked(source)
    b, controls = split_writers(a)
    check_shape(a, blocked_pairs=True)
    check_shape(b, writer_pairs=True)
    assert set(copies) == set(a.blocked) and set(controls) == set(b.blocked)
    assert set(controls.values()) <= set(copies)
    assert bool(source.conflict()) == bool(a.conflict()) == bool(b.conflict())

    # Each private port on a copy has a unique owner in the new reference.
    owner = {p: w for w in a.writers for p in w}
    group = {}
    for pair, lesson in copies.items():
        private, = pair - source.ports
        group.setdefault(lesson, owner[private])
        assert group[lesson] == owner[private]

    # Reconstruct the controls from the private ends of the new writer pairs.
    pair_at = {}
    for pair in b.writers[:-1]:
        p, = pair & a.ports
        pair_at[p] = pair
    replacements = {}
    for w in a.writers[:-1]:
        if w.isdisjoint(pair_at):
            continue
        pairs = [pair_at[p] for p in w]
        control = frozenset().union(*pairs) - w
        assert control in controls and w & controls[control]
        replacements[w] = pairs, control

    a_catalogue, b_catalogue = set(a.order), set(b.order)
    for solution in solutions:
        first = solution.intersection(source.writers)
        first.update(pair for pair, j in copies.items() if j in solution)
        first.update(group[j] for j in source.blocked if j not in solution)
        assert first <= a_catalogue
        check_cover(a, first)
        assert {copies[c] for c in first if c in copies} == solution.intersection(source.blocked)

        second = first.intersection(a.blocked)
        for w in a.writers[:-1]:
            if w not in replacements:
                assert w in first
            else:
                pairs, control = replacements[w]
                if w in first:
                    second.update(pairs)
                else:
                    second.add(control)
        assert second <= b_catalogue
        check_cover(b, second)
        # Any answer omitted by this particular lift must map to an omitted original.
        assert all(copies[controls[c]] not in solution for c in b.blocked if c not in second)


def check_marked():
    stats = Counter()
    clauses = [tuple(i * sign for i, sign in enumerate(row, 1) if sign)
               for row in product((-1, 0, 1), repeat=3)]
    for size in range(4):
        for formula in combinations(clauses, size):
            for mark in (1, 2, 3):
                lessons, orders = one_hole.build(3, formula, mark)
                ports = frozenset().union(*lessons.values())
                ids = {p: i for i, p in enumerate(sorted(ports))}
                masks = {j: frozenset(ids[p] for p in lesson) for j, lesson in lessons.items()}
                reduced = {j: t for j, t in lessons.items() if j != "D"}
                covers = sorted(one_hole.covers(reduced, ports), key=sorted)
                allowed = one_hole.expected(3, formula, mark)
                assert {int("A1" in q) for q in covers} == allowed
                solutions = [{masks[j] for j in q} for q in covers]
                witness = solutions[0] if solutions else set()

                def oracle(record):
                    # Only a simulation. The witness was obtained by exponential enumeration.
                    stats["steps"] += 1
                    return next(j for j in record.blocked if j not in witness)

                for order in orders:
                    record = Recording(masks[j] for j in order)
                    end, log = one_hole.replay(lessons, order)
                    assert end == ports
                    assert record.writers == tuple(masks[j] for j, changes in log if changes)
                    assert repairable(record, oracle) == bool(allowed)
                    check_lifts(record, solutions)
                    stats["records"] += 1
                    stats["repairable"] += bool(allowed)
                    stats["lifts"] += len(solutions)
    assert stats == {"records": 19824, "repairable": 17118, "steps": 329163, "lifts": 145704}
    print("Marked recordings / repairable with free opening", stats["records"], stats["repairable"])
    print("Deletions simulated with an enumeration oracle", stats["steps"])
    print("Covers lifted through both transformations, counting both orders", stats["lifts"])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_marked()
