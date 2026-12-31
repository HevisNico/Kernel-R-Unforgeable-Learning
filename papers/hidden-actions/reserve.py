#!/usr/bin/env python3
"""Finite checks for the reserve construction. Python 3, standard library.

Run python3 reserve.py. The checks enumerate answer families, centres and
query schedules, not arbitrary networks or readers. The lower bound for all
readers is a paper argument.
"""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import factorial


def radius(words):
    """Return a minimum enclosing Hamming radius and a witnessing centre."""
    def worst(z):
        return max(sum(u != v for u, v in zip(a, z)) for a in words)

    return min((worst(z), z) for z in product((0, 1), repeat=len(words[0])))


def visit_radius(words, t):
    """Independent enumeration by the number of default ones per address."""
    return min(max(sum(abs(t * u - v) for u, v in zip(a, counts)) for a in words)
               for counts in product(range(t + 1), repeat=len(words[0])))


def step(state, cap, lesson):
    """One synchronous lesson in topological order, with gains read before writes.

    Ports are grouped by cell. First come the one-port clock cells, then
    the m two-port relays, then the m-port record. External line i is bit i.
    The common input is bit m. Each threshold equals the cap.
    """
    m = len(state[-1])
    clock_end = len(state) - m - 1
    after, trace = [], []

    def read(gains, mask):
        score = sum(g for g, active in zip(gains, mask) if active)
        fired = score >= cap
        trace.append((mask, score, fired))
        after.append(gains if fired else tuple(min(cap, g + int(active))
                                               for g, active in zip(gains, mask)))
        return fired

    clock = bool(lesson & (1 << m))
    for gains in state[:clock_end]:
        clock = read(gains, (clock,))
    arrivals = tuple(read(gains, (bool(lesson & (1 << i)), clock))
                     for i, gains in enumerate(state[clock_end:-1]))
    read(state[-1], arrivals)
    return tuple(after), tuple(trace)


def reserve(state, cap):
    return sum(cap - g for cell in state for g in cell)


@lru_cache(None)
def train(defects, cap):
    """Start at zero. True positions in defects must end at zero in the record."""
    m, r = len(defects), sum(defects)
    k = m - r
    x = 1 << m
    selectors = [x | (1 << i) for i in range(m)]
    blocks = (selectors + [q for q, d in zip(selectors, defects) if not d]
              + [x] + [q for q, d in zip(selectors, defects) if d])
    lessons = [q for q in blocks for _ in range(cap)]
    assert Counter(lessons) == Counter([x] * cap + selectors * (2 * cap))
    state = ((0,),) * (m + k) + ((0, 0),) * m + ((0,) * m,)
    for q in lessons:
        state, _ = step(state, cap, q)
    assert all(g == cap for cell in state[:-1] for g in cell)
    assert state[-1] == tuple(0 if d else cap for d in defects)
    assert reserve(state, cap) == cap * r

    # All nonempty unions are precisely x plus any subset of the m private
    # inputs. Compare every mask, score and firing to the same reference.
    for subset in range(1 << m):
        after, trace = step(state, cap, x | subset)
        assert after == state
        expected = [((True,), cap, True)] * (m + k)
        for i in range(m):
            active = bool(subset & (1 << i))
            expected.append(((active, True), cap * (1 + active), True))
        expected.append(((True,) * m, cap * k, True))
        assert trace == tuple(expected)
    return state


@lru_cache(None)
def check_word(word, centre, r, t, numbered):
    n = len(word)
    cap = 1 if numbered else t
    bits = tuple(u for u in word for _ in range(t)) if numbered else word
    mismatches = tuple(u != v for u, v in zip(bits, centre))
    holes = r - sum(mismatches)
    assert 0 <= holes <= r
    defects = mismatches + (True,) * holes + (False,) * (r - holes + 1)
    initial = train(defects, cap)
    assert reserve(initial, cap) == cap * r

    @lru_cache(None)
    def schedules(state, visits):
        # Equal pairs (state, visits) have exactly the same legal suffixes.
        total = 0
        for i, count in enumerate(visits):
            if count == t:
                continue
            j = i * t + count if numbered else i
            after, trace = step(state, cap, 1 << j)
            fired = trace[-1][-1]
            answer = centre[j] if fired else 1 - centre[j]
            assert answer == word[i]
            assert reserve(state, cap) - reserve(after, cap) == mismatches[j]
            nxt = visits[:i] + (count + 1,) + visits[i + 1:]
            total += schedules(after, nxt)
        if not total:
            assert reserve(state, cap) == cap * holes
            return 1
        return total

    count = schedules(initial, (0,) * n)
    assert count == factorial(n * t) // factorial(t) ** n
    return count


def check(n, t):
    alphabet = list(product((0, 1), repeat=n))
    families = words = schedules = improved = 0
    for mask in range(1, 1 << len(alphabet)):
        family = [a for i, a in enumerate(alphabet) if mask & (1 << i)]
        families += 1
        words += len(family)
        r, z = radius(family)
        expanded = [tuple(u for u in a for _ in range(t)) for a in family]
        rv, zv = radius(expanded)
        assert rv == visit_radius(family, t) <= t * r
        improved += int(rv < t * r)
        if len(family) == 2:
            dist = sum(u != v for u, v in zip(*family))
            assert r == (dist + 1) // 2 and rv == (t * dist + 1) // 2
        for a in family:
            count = check_word(a, z, r, t, False)
            assert count == check_word(a, zv, rv, t, True)
            schedules += count
    print(f"n={n} t={t}: {families} families, {words} words, "
          f"{schedules} schedules per interface, {improved} strict savings")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for size in (1, 2, 3):
        for repetitions in (1, 2):
            check(size, repetitions)
    print("All checks passed.")
