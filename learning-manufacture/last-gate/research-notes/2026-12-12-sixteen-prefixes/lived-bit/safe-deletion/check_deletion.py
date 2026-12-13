"""Finite checks for safe deletion. Run from here with python3 -B check_deletion.py."""

from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random

from matching import cover_by_pairs, has_perfect_matching
from safe_deletion import (
    Recording, choose_safe, repairable, split_blocked, split_writers, terminal, via_splits,
)


def brute_matching(n, edges):
    """Independent perfect matching test by pairing the first available vertex."""
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)

    @lru_cache(None)
    def visit(free):
        if not free:
            return True
        i = min(free)
        return any(visit(free - {i, j}) for j in adj[i] & free)

    return visit(frozenset(range(n)))


def check_matching():
    total = 0
    for n in range(7):
        pairs = list(combinations(range(n), 2))
        for k in range(len(pairs) + 1):
            for edges in combinations(pairs, k):
                assert has_perfect_matching(n, edges) == brute_matching(n, edges)
                total += 1
    print("All simple graphs through six vertices", total)
    rng = Random(137)
    count = 0
    for n in range(8, 21, 2):
        for _ in range(1500):
            p = rng.random()
            edges = [e for e in combinations(range(n), 2) if rng.random() < p]
            rng.shuffle(edges)
            assert has_perfect_matching(n, edges) == brute_matching(n, edges)
            count += 1
    print("Seeded graphs on 8 to 20 vertices", count)


def covers(record):
    """Exact covers after deleting D. Independent of matching and terminal propagation."""
    incident = {p: [] for p in record.ports}
    for s in record.order[:-1]:
        for p in s:
            incident[p].append(s)
    ordered = sorted(record.ports, key=lambda p: (len(incident[p]), p))

    def search(free, start):
        if not free:
            yield frozenset()
            return
        while ordered[start] not in free:
            start += 1
        for s in incident[ordered[start]]:
            if s <= free:
                for rest in search(free - s, start + 1):
                    yield rest | {s}

    return set(search(record.ports, 0))


def partitions(ports):
    if not ports:
        yield []
        return
    first = min(ports)
    for k in range(3):
        for rest in combinations(sorted(ports - {first}), k):
            block = frozenset((first, *rest))
            for tail in partitions(ports - block):
                yield [block, *tail]


def blocked_sets(options, degrees, start=0):
    """Each port already has one writer. Add up to two blocked occurrences."""
    yield []
    for i in range(start, len(options)):
        lesson = options[i]
        if all(degrees[p] < 2 for p in lesson):
            degrees.update(lesson)
            for tail in blocked_sets(options, degrees, i + 1):
                yield [lesson, *tail]
            degrees.subtract(lesson)


def recordings(n):
    ports = frozenset(range(n))
    last = frozenset({0})
    for writers in partitions(ports - last):
        options = [frozenset(s) for k in (1, 2, 3) for s in combinations(range(n), k)
                   if frozenset(s) not in writers + [last]]
        for blocked in blocked_sets(options, Counter()):
            yield Recording([*writers, *blocked, last])


def check_shape(record, blocked_pairs=False, writer_pairs=False):
    if writer_pairs:
        assert all(len(w) == 2 for w in record.writers[:-1])
    if blocked_pairs or writer_pairs:
        counts = Counter(p for s in record.blocked for p in s)
        for s in record.blocked:
            degree = sum(counts[p] - 1 for p in s)
            assert degree <= 1
            if blocked_pairs or degree:
                assert len(s) == 2


def check_projection(source, target, project, before, after, *, copies):
    """Test every possible answer, including a control or an isolated blocked lesson."""
    assert set(project) == set(target.blocked) and set(project.values()) <= set(source.blocked)
    assert bool(source.conflict()) == bool(target.conflict())
    assert len(before) == len(after)
    for answer, original in project.items():
        new_count = sum(answer not in cover for cover in after)
        old_count = sum(original not in cover for cover in before)
        if copies:
            assert new_count == old_count
        else:
            assert new_count <= old_count
    # Blocked writes determine the entire cover once the old writers are fixed.
    old_masks = Counter(q.intersection(source.blocked) for q in before)
    if copies:
        masks = Counter(frozenset(project[s] for s in q if s in project) for q in after)
    else:
        masks = Counter(q.intersection(source.blocked) for q in after)
    assert masks == old_masks


def check_small():
    stats = Counter()
    for n in range(1, 6):
        for record in recordings(n):
            stats["records"] += 1
            before = covers(record)
            pair = record.conflict()
            if pair is None:
                assert choose_safe(record) is None and via_splits(record) is None
                assert terminal(record) == bool(before)
                stats["terminal"] += 1
            else:
                safe = set()
                for s in record.blocked:
                    reduced = record.without(s)
                    assert reduced.writers == record.writers
                    after = covers(reduced)
                    assert after == {q for q in before if s not in q}
                    stats["deletions"] += 1
                    if not before or after:
                        safe.add(s)
                    else:
                        stats["fatal"] += 1
                assert choose_safe(record) in safe
                assert repairable(record) == bool(before)
                stats["choices"] += 1
            if max(map(len, record.order)) <= 2:
                assert cover_by_pairs(record.ports, record.order[:-1]) == bool(before)
                stats["pair_choices"] += int(bool(pair))

            a, pa = split_blocked(record)
            b, pb = split_writers(record)
            ab, pab = split_writers(a)
            check_shape(a, blocked_pairs=True)
            check_shape(ab, writer_pairs=True)
            assert all(len(w) == 2 for w in b.writers[:-1])
            ca, cb, cab = covers(a), covers(b), covers(ab)
            check_projection(record, a, pa, before, ca, copies=True)
            check_projection(record, b, pb, before, cb, copies=False)
            check_projection(a, ab, pab, ca, cab, copies=False)
            stats["copy_answers"] += len(pa)
            stats["writer_answers"] += len(pb)
            stats["composed_answers"] += len(pab)
            if pair:
                for answer in pab:
                    if not cab or any(answer not in q for q in cab):
                        assert pa[pab[answer]] in safe
                if n <= 4:
                    assert repairable(record, via_splits) == bool(before)
    assert stats["records"] == 38721 and stats["choices"] == 37315
    print("Reference partitions through five ports", stats["records"])
    print("Terminal cases", stats["terminal"])
    print("Candidate deletions / fatal deletions", stats["deletions"], stats["fatal"])
    print("Selector calls with a conflict / pair-only subset", stats["choices"], stats["pair_choices"])
    print("Projected answers after splitting blocked lessons", stats["copy_answers"])
    print("Projected answers after splitting writers", stats["writer_answers"])
    print("Projected answers after both transformations", stats["composed_answers"])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_matching()
    check_small()
