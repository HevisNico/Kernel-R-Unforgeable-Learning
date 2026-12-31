#!/usr/bin/env python3
"""Finite checks for two persistent reader states. Run python3 controller.py.

Compare the formula with a separate adversarial game for every ordered pair
of defaults. Test a minimizing dictionary reader on all query schedules for
each family. This does not search over arbitrary networks or readers.
"""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import factorial

from reserve import reserve, step, train


def errors(word, centre):
    return {i for i, bit in enumerate(word) if bit != centre[i]}


def drop(left, i):
    return left[:i] + (left[i] - 1,) + left[i + 1:]


def game(word, centres, t):
    """Ask a current disagreement. Give the reader any next state for free."""
    @lru_cache(None)
    def value(left, state):
        moves = [i for i in errors(word, centres[state]) if left[i]]
        if not moves:
            return 0
        return 1 + max(min(value(drop(left, i), j) for j in range(len(centres)))
                       for i in moves)

    return value((t,) * len(word), 0)


def profile(word, centres, t):
    differences = [errors(word, z) for z in centres]
    distance = min(map(len, differences))
    cost = max((min(t * len(d) + (i not in d) for d in differences)
                for i in differences[0]), default=0)
    covered = set().union(*(d for d in differences if len(d) == distance))
    surcharge = not differences[0] <= covered
    assert cost == t * distance + surcharge
    assert cost == game(word, centres, t)
    return distance, cost, surcharge


def exercise(word, t, gains, read):
    """All full query orders, checking answers at every prefix."""
    @lru_cache(None)
    def count(gains, state, left):
        total = 0
        for i, remaining in enumerate(left):
            if remaining:
                after, nxt, answer = read(gains, state, i)
                assert answer == word[i]
                total += count(after, nxt, drop(left, i))
        return total or 1

    paths = count(gains, 0, (t,) * len(word))
    assert paths == factorial(t * len(word)) // factorial(t) ** len(word)
    return paths


@lru_cache(None)
def probe(gains, cap, port):
    after, trace = step(gains, cap, 1 << port)
    return after, trace[-1][-1]


def dictionary(family, centres, t, budget):
    """One port per candidate. Only a silence identifies the target."""
    def read(gains, state, i):
        default = centres[state][i]
        for port, candidate in enumerate(family):
            if candidate[i] == default:
                continue
            gains, fired = probe(gains, budget, port)
            if not fired:
                distances = [len(errors(candidate, z)) for z in centres]
                if distances[state] > min(distances):
                    state = min(range(len(centres)),
                                key=lambda j: (distances[j], centres[j][i] == candidate[i]))
                return gains, state, candidate[i]
        return gains, state, default

    if not budget:
        assert family == [centres[0]]
    schedules = 0
    for word in family:
        gains = train(tuple(a == word for a in family), budget) if budget else ()
        assert reserve(gains, budget) == budget
        schedules += exercise(word, t, gains, read)
    return schedules


def compact(cube, centres, r, t):
    """Check the separate construction using one unit to store a centre index."""
    n = len(cube[0])
    start = n + r + 1
    m = start + len(centres)
    clock = 2 * m - r
    x = 1 << m
    selectors = [x | (1 << i) for i in range(m)]

    def read(gains, state, i):
        for j in range(len(centres)):
            gains, fired = probe(gains, t, start + j)
            if not fired:
                state = j
        gains, fired = probe(gains, t, i)
        return gains, state, centres[state][i] ^ int(not fired)

    schedules = 0
    for word in cube:
        index = min(range(len(centres)), key=lambda j: len(errors(word, centres[j])))
        diff = errors(word, centres[index])
        deficits = [t * (i in diff) for i in range(n)]
        deficits += [t] * (r - len(diff)) + [0] * (len(diff) + 1)
        deficits += [int(j == index) for j in range(len(centres))]
        lessons = [q for q in selectors for _ in range(t)]
        lessons += [q for q, d in zip(selectors, deficits) for _ in range(t - d)]
        assert len(lessons) + 1 == clock * t
        lessons += [x] * (t + 1)
        lessons += [q for q, d in zip(selectors, deficits) for _ in range(d)]
        assert Counter(lessons) == Counter(selectors * (2 * t) + [x] * (t + 1))
        gains = ((0,),) * clock + ((0, 0),) * m + ((0,) * m,)
        for q in lessons:
            gains, _ = step(gains, t, q)
        assert gains[-1] == tuple(t - d for d in deficits)
        assert reserve(gains, t) == t * r + 1
        for subset in range(1 << m):
            after, trace = step(gains, t, x | subset)
            assert after == gains
            expected = [((True,), t, True)] * clock
            for i in range(m):
                active = bool(subset & (1 << i))
                expected.append(((active, True), t * (1 + active), True))
            expected.append(((True,) * m, (m - r) * t - 1, True))
            assert trace == tuple(expected)
        schedules += exercise(word, t, gains, read)
    return schedules


def check(n, t):
    cube = list(product((0, 1), repeat=n))
    pairs = list(product(cube, repeat=2))
    profiles = {c: {x: profile(x, c, t) for x in cube} for c in pairs}
    extra = schedules = 0
    for mask in range(1, 1 << len(cube)):
        family = [x for i, x in enumerate(cube) if mask & (1 << i)]
        radii = {c: max(profiles[c][x][0] for x in family) for c in pairs}
        r = min(radii.values())
        budget, centres = min((max(profiles[c][x][1] for x in family), c)
                              for c in pairs)
        feasible = any(radii[c] == r and all(d < r or not surcharge
                       for d, _, surcharge in (profiles[c][x] for x in family))
                       for c in pairs)
        assert budget == t * r + int(not feasible)
        extra += int(not feasible)
        schedules += dictionary(family, centres, t, budget)
    print(f"n={n} t={t}: {mask} families, {extra} require +1, "
          f"{schedules} dictionary schedules")
    if n == 3:
        # The last mask is the full cube. Check every ordered pair, including
        # repeated centres, and the witness behind the tiling lower bound.
        assert r == 1 and budget == t + 1
        tilings = 0
        for c in pairs:
            if radii[c] > 1:
                assert max(row[1] for row in profiles[c].values()) >= 2 * t
                continue
            tilings += 1
            assert all(sum(len(errors(x, z)) <= 1 for z in c) == 1 for x in cube)
            for x in cube:
                if len(errors(x, c[1])) == 1:
                    assert profiles[c][x][1] == t + 1
        assert tilings == 8
        count = compact(cube, (cube[0], cube[-1]), 1, t)
        print(f"  full cube: {tilings} ordered tilings, budget {budget}, "
              f"{count} compact schedules")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for size in (1, 2, 3):
        for repetitions in (1, 2):
            check(size, repetitions)
    print("All checks passed.")
