"""Sharpness of the fourth-record assumption, and finite readout margins."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product, combinations

from relay import V, CHORDS, NBR, blocked, hp, run
from sim import require


def alignment():
    # Three lists allow all possible ways of spreading a triple across lists.
    size = 4
    aligned = [(-1,) * size, (1,) * size]
    balanced = [s for s in product((-1, 1), repeat=size) if not sum(s)]
    law = defaultdict(F)
    for lists, mass in ((aligned, F(1, size)), (balanced, F(size - 1, size))):
        for x, y, z in product(lists, repeat=3):
            law[x + y + z] += mass / len(lists)**3
    require(sum(law.values()) == 1, "list law")
    tested = 0
    for indices in combinations(range(3 * size), 3):
        counts = defaultdict(F)
        for word, p in law.items():
            counts[tuple(word[i] for i in indices)] += p
        require(set(counts.values()) == {F(1, 8)} and len(counts) == 8,
                "three-wise product law")
        tested += 1
    four = sum(p for word, p in law.items() if min(word[:4]) > 0)
    require(four == F(1, 8) and four != F(1, 16), "four-record obstruction")
    row = sum(F((s > 0) * (1 + (t > 0)), 8) for s, t in product((-1, 1), repeat=2))
    require(row == F(3, 8), "positive endpoint row")
    print(f"{tested} uniform triples, first-list P(all positive) = {four}, "
          f"aligned positive row = {row}.")


def margins():
    lower = (hp(.536) / (2 * hp(.897) + hp(.536))
             * hp(.988) / (5 * hp(.636) + hp(.988))
             * hp(.769) / (5 * hp(.564) + hp(.769)))
    upper = hp(.340) / (5 * hp(.738) + hp(.340))
    require(lower > .0025 and upper < .368, "analytic bounds")
    print(f"One-step lower and row upper bounds (rounded): {lower:.6f}, {upper:.6f}.")
    mask = frozenset(sorted(CHORDS)[:2])
    tests = 0
    for start in (0, 8):
        for u in V:
            pair = [run(mask, start + 1, (u, start, step)) for step in (-.01, .01)]
            for v in V:
                lo, hi = [cells["m", v].fires[start] for cells in pair]
                present = u in NBR[v] and not blocked(mask, u, v)
                require(hi - lo > .00005 if present else abs(hi - lo) < 1e-10,
                        "one-step gap")
                for e1, e2 in product((-1e-5, 1e-5), repeat=2):
                    detected = (hi + e2) - (lo + e1) > .000025
                    require(present == detected, "noisy readout")
                    tests += 1
    print(f"{tests} noisy one-step readout comparisons passed.")


def bisection():
    # Finite illustration only. The decoder takes an ordinary list of edges.
    from math import log, log1p
    x = 1e-5
    require(-x * log(x) - (1 - x) * log1p(-x) < 1 / 2304, "entropy")
    cycle = [(i, (i + 1) % 16) for i in range(16)]
    matching = [(1, 15), (12, 2), (10, 6), (3, 8), (13, 5), (4, 0), (11, 7), (9, 14)]
    require(sorted(v for e in matching for v in e) == list(range(16)), "matching")
    require(all(abs(a - b) not in (1, 15) for a, b in matching), "simple host")
    halves = [set((0,) + rest) for rest in combinations(range(1, 16), 7)]

    def minimum(edges):
        return min(sum((a in s) != (b in s) for a, b in edges) for s in halves)

    for indices, answer in [((0, 1, 2, 3), 2), ((0, 1, 2, 4), 3), ((0, 1, 4, 5), 4)]:
        graph = cycle + [matching[i] for i in indices]
        renamed = [((a * 7 + 3) % 16, (b * 7 + 3) % 16) for a, b in reversed(graph)]
        require(minimum(graph) == minimum(renamed) == answer, "bisection")
    print(f"{len(halves)} bisections per graph. Minima 2, 3, 4 preserved by relabelling.")


if __name__ == "__main__":
    alignment()
    margins()
    bisection()
