#!/usr/bin/env python3
"""Count small catalogues whose induced graph is precisely a matching."""

from collections import Counter
from itertools import combinations
from math import comb, factorial

from active import check


def partitions(unused, r):
    if not unused:
        yield ()
        return
    first = min(unused)
    for rest in combinations(sorted(unused-{first}), r-1):
        block = frozenset((first, *rest))
        for tail in partitions(unused-block, r):
            yield (block,) + tail


def count(q, r, sizes):
    m, h = q*r, q//2
    pts = frozenset(range(m))
    parts = list(partitions(pts, r))
    check(len(parts)*factorial(r)**q*factorial(q) == factorial(m), "partitions")
    tiles = []
    for side in combinations(range(m), r):
        a = frozenset(side)
        for other in combinations(sorted(pts-a), r):
            if side[0] < other[0]:
                tiles.append(frozenset((a, frozenset(other))))
    total = len(tiles)
    check(total*2 == comb(m, r)*comb(m-r, r), "tile count")
    ids = {tile: i for i, tile in enumerate(tiles)}
    containing = [set() for _ in tiles]
    for j, part in enumerate(parts):
        for edge in combinations(part, 2):
            containing[ids[frozenset(edge)]].add(j)
    matchings = factorial(q)//(2**h*factorial(h))
    n = hits = 0
    for l in sizes:
        success = 0
        for subset in combinations(range(total), l):
            n += 1
            degrees = {}
            for i in subset:
                for j in containing[i]:
                    degrees.setdefault(j, Counter()).update(tiles[i])
            success += sum(len(d) == q and max(d.values()) == 1 for d in degrees.values())
        expected = 0 if l < h else len(parts)*matchings*comb(total-comb(q, 2), l-h)
        check(success == expected, "sampling without replacement")
        hits += success
    print(f"q={q}, r={r}: {len(parts)} partitions, {n} catalogues, {hits} incidences.")


if __name__ == "__main__":
    count(6, 1, range(16))
    count(4, 2, (1, 2))
    count(2, 3, range(11))
