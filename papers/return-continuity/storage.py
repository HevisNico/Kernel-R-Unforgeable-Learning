"""Finite checks for material succession and anonymous storage.

Run with python3 storage.py (Python 3.10+, standard library).
"""

from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb


# Right and down count each undirected bond of the periodic square once.
EDGES = [(8 * i + j, 8 * r + c)
         for i, j in product(range(8), repeat=2)
         for r, c in ((i, (j + 1) % 8), ((i + 1) % 8, j))]


def boundary():
    best = [129] * 65
    count = 0
    for widths in combinations_with_replacement(range(9), 8):
        # Two cuts per partial row. Cyclic variation costs at least twice
        # the range. Sorted, nested rows attain both bounds simultaneously.
        bound = 2 * (sum(0 < w < 8 for w in widths) + widths[-1] - widths[0])
        mask = [j < w for w in widths for j in range(8)]
        assert sum(mask[u] != mask[v] for u, v in EDGES) == bound
        size = sum(widths)
        best[size] = min(best[size], bound)
        count += 1
    assert count == comb(16, 8) and best == best[::-1]
    assert best[6] == 10 and min(best[7:58]) == best[7] == 12 and best[32] == 16
    # If all parts had size <= 6, gathering parts until size >= 7 would
    # give size 7..12 with at most the original number of crossing bonds.
    # Three changing frames cannot fit. Two must lose equal numbers.
    assert 3 * min(best[1:7]) > 11
    assert [s for s in range(1, 7) if 2 * best[s] <= 11] == [1]
    print(f"Torus: {count} profiles, minimum boundary at 6, 7, 32 = "
          f"{best[6]}, {best[7]}, {best[32]}")


def bonds(frames):
    return {tuple(sorted((frame[u], frame[v]))) for frame in frames for u, v in EDGES}


def succession():
    initial = (tuple(range(64)), tuple(range(64, 128)))

    def path(indices):
        frames = initial
        for i in indices:
            a, b = map(list, frames)
            a[i], b[i] = b[i], a[i]
            new = (tuple(a), tuple(b))
            before, after = bonds(frames), bonds(new)
            assert len(before - after) == len(after - before) == 8 <= 11
            for old, same, other in zip(frames, new, reversed(new)):
                assert len(set(old).intersection(same)) == 63
                assert len(set(old).intersection(other)) == 1
            frames = new
        return frames

    # Keep frame order only to follow each unique majority successor.
    x, y = path(range(32)), path(range(32, 64))
    assert x == y[::-1] and bonds(x) == bonds(y)
    assert all(len(set(a).intersection(b)) == 32 for a in initial for b in x)
    assert len(bonds(initial) - bonds(x)) == 32 > 11
    assert path(range(64)) == initial[::-1]
    print("Succession: 8 lost bonds per step, 63/64 overlap, opposite 32/32 histories")


def words(n, k):
    # An indexed fragment (i, value) is represented by 5*i + value.
    assert 1 <= k <= n <= 5
    for coeff in product(range(5), repeat=k):
        yield tuple(5 * i + sum(a * i**j for j, a in enumerate(coeff)) % 5
                    for i in range(n))


def replacements(row, count):
    # One extra symbol represents all invalid fragments. Rewriting a
    # fragment unchanged pads any smaller budget to exactly count.
    n = len(row)
    for slots in combinations(range(n), count):
        for values in product(range(5 * n + 1), repeat=count):
            new = list(row)
            for i, value in zip(slots, values):
                new[i] = value
            yield tuple(sorted(new))


def storage(n, t, h):
    k = n - t - h
    book = list(words(n, k))
    points = list(map(frozenset, book))

    @cache
    def candidates(row, need):
        # A word has one fragment per index. Duplicates never add matches.
        seen = frozenset(row)
        return frozenset(i for i, word in enumerate(points) if len(word & seen) >= need)

    early, late = set(), set()
    paths = 0
    for i, word in enumerate(book):
        for order in permutations(word):
            assert candidates(order, k) == frozenset([i])
        for pre in replacements(word, t - h):
            pool = candidates(pre, k)
            assert i in pool and len(pool) <= comb(n, k)
            early.add(pool)
            union = set()
            # Every late choice of slots is allowed, including an early
            # slot again. Sorting merely permutes the available choices.
            for post in replacements(pre, h):
                final = candidates(post, n - t)
                assert i in final and final <= pool
                late.add(final)
                union.update(final)
                paths += 1
            # Any K matching fragments can be extended by h rewrites.
            assert union == pool
    assert paths == 5**k * comb(n, t - h) * comb(n, h) * (5 * n + 1)**t
    print(f"n={n} t={t} h={h} K={k}: {paths} paths, "
          f"{len(early)}/{len(late)} distinct early/final lists, "
          f"max early {max(map(len, early))} <= {comb(n, k)}")


def threshold():
    # n=4, t=h=2. Two disjoint pairs can support different histories.
    for a, b in combinations(words(4, 1), 2):
        mixed = a[:2] + b[2:]
        assert a != b and all(mixed in replacements(word, 2) for word in (a, b))
    print("n=4 t=2 h=2 K=0: every pair of distinct words has a common readout")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    boundary()
    succession()
    storage(4, 2, 0)
    storage(4, 2, 1)
    storage(5, 2, 1)
    threshold()
