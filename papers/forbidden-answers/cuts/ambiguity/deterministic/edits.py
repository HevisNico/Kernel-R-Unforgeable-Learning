"""Small support systems. Compare seed enumeration with independent edit distances."""

from collections import Counter, deque
from itertools import combinations


def mask(indices):
    return sum(1 << i for i in indices)


def closure(rows, seed):
    known = seed
    while True:
        for row in rows:
            missing = row & ~known
            if missing.bit_count() == 1:
                known |= missing
                break
        else:
            return known


def distances(u, k, v):
    universe = sorted(mask(row) for row in combinations(range(u), k))
    all_known = (1 << u) - 1
    small = [mask(s) for s in combinations(range(u), k - 1)]
    seeds = [mask(s) for i in range(k - 1, u + 1) for s in combinations(range(u), i)]
    hosts = list(combinations(universe, v))

    # Sources for a breadth-first search in the graph of one-row replacements.
    sources = [rows for rows in hosts if any(closure(rows, s) == all_known for s in small)]
    queue = deque(sources)
    distance = dict.fromkeys(sources, 0)
    while queue and len(distance) < len(hosts):
        rows = queue.popleft()
        for new in universe:
            if new in rows:
                continue
            for i in range(v):
                other = tuple(sorted(rows[:i] + (new,) + rows[i+1:]))
                if other not in distance:
                    distance[other] = distance[rows] + 1
                    queue.append(other)

    assert len(distance) == len(hosts)
    for rows in hosts:
        first = next(s for s in seeds if closure(rows, s) == all_known)
        assert distance[rows] == first.bit_count() - (k - 1)
    return Counter(distance.values())


def check_edits():
    total = 0
    for u, k, v in [(5, 3, 3), (6, 3, 4), (6, 3, 5), (6, 4, 3), (6, 4, 4)]:
        counts = distances(u, k, v)
        total += sum(counts.values())
        print(f"u={u}, k={k}, v={v}: edit histogram {sorted(counts.items())}")
    print(f"Edit theorem: {total} simple labelled support families")
