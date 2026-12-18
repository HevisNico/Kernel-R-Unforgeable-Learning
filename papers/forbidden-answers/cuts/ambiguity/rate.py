"""Finite checks for the cover size, column lists and the cost of freeing a letter."""

from collections import Counter
from itertools import combinations, permutations, product


def check_cover():
    edges = list(combinations(range(4), 2))
    signatures = {e: sum((((z >> e[0]) ^ (z >> e[1])) & 1) << z for z in range(16))
                  for e in edges}
    assert {(a ^ b).bit_count() for a, b in combinations(signatures.values(), 2)} == {8}
    # Exhaust all centers, not just signatures. At radius 1/4, the inner
    # product bound with tau = 0 allows 4 representatives.
    largest = max(sum((x ^ center).bit_count() <= 4 for x in signatures.values())
                  for center in range(1 << 16))
    assert largest <= 4
    print(f"Binary signatures: 65536 centers, largest radius-four list {largest}")

    def image(host):
        return frozenset(sum(((signatures[e] >> z) & 1) << j for j, e in enumerate(host))
                         for z in range(16))

    counts = Counter(image(host) for host in permutations(edges))
    assert len(counts) == 30 and set(counts.values()) == {24}
    images = list(counts)
    # D=1 needs one answer per image. D=3 permits constant one.
    distances = [[min((x ^ y).bit_count() for y in words) for x in range(64)]
                 for words in images]
    assert set(map(max, distances)) == {2}
    near = [{x for x, d in enumerate(ds) if d < 2} for ds in distances]
    compatible = [{j for j, other in enumerate(images) if words <= near[j] and other <= near[i]}
                  for i, words in enumerate(images)]

    def families(left, chosen):
        if chosen:
            yield chosen
        while left:
            i = left.pop()
            yield from families(left & compatible[i], chosen | {i})

    all_ids = set(range(len(images)))
    classes = sorted(families(all_ids.copy(), set()), key=len, reverse=True)
    for group in classes:
        accepted = set().union(*(images[i] for i in group))
        assert all(accepted <= near[i] for i in group)
    cap = len(classes[0])
    assert cap == 6

    def partition(left, slots):
        if not left:
            return []
        if len(left) > slots * cap:
            return None
        first = min(left)
        for group in classes:
            if first in group and group <= left:
                rest = partition(left - group, slots - 1)
                if rest is not None:
                    return [group] + rest
        return None

    assert partition(all_ids, 5) is None
    cover = partition(all_ids, 6)
    assert len(cover) == 6 and set.union(*cover) == all_ids
    print(f"K4: {sum(counts.values())} hosts, {len(classes)} nonempty compatible families at D=2,"
          f" maximum size {cap}, minimum cover sizes at D=1,2,3: {len(images)},{len(cover)},1")


def check_free_letter(times):
    # Three omitted S3 products use one free letter, at different ends.
    # A test fixes the three neighbors, and all three proposed targets.
    group = range(6)
    tests = 0
    worst = 0
    for x, y, z in product(group, repeat=3):
        rows = [(times[g][x], times[y][g], times[g][z]) for g in group]
        for a, b, c in product(group, repeat=3):
            losses = [(i != a) + (j != b) + (k != c) for i, j, k in rows]
            assert sum(losses) == 15
            worst = max(worst, min(losses))
            tests += 1
    assert worst == 2
    print(f"S3 free letter: {tests} contexts and targets, mean loss 5/2, worst minimum {worst}")


def check_rate(times):
    check_cover()
    check_free_letter(times)
