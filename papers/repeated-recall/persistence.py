#!/usr/bin/env python3
"""Persistent reader checks. Python >= 3.10, standard library only.

One block per coordinate. A call sees the probe interface and its retained
integer state. The harness alone knows the word and inspects exact replays.
"""
from collections import Counter
from itertools import combinations, product


def projections(n, family):
    """Check s_M both by fiber sizes and by separating (M+1)-subsets."""
    subsets = sorted(range(1 << n), key=int.bit_count)
    sizes = {s: max(Counter(x & s for x in family).values()) for s in subsets}
    previous = n
    for m in range(1, len(family) + 1):
        # A selected column must vary somewhere in every (m+1)-subset.
        conflicts = set()
        for group in combinations(family, m + 1):
            varying = 0
            for x in group[1:]:
                varying |= x ^ group[0]
            conflicts.add(varying)
        feasible = [s for s in subsets if sizes[s] <= m]
        assert feasible == [s for s in subsets if all(s & v for v in conflicts)]
        best = feasible[0].bit_count()
        assert best <= previous and (best == 0) == (m == len(family))
        assert len(family) <= m * (1 << best)
        previous = best
        if m == 1:
            separating = feasible[0]
            assert len({x & separating for x in family}) == len(family)
    return separating


def network(n, word):
    cells = [(word >> i) & 1 for i in range(n)]  # X=0, Y=1, Z=2

    def probe(i, mask):
        state = cells[i]
        if mask == 'abc':
            # Only used immediately after c fires, hence at rest.
            return ('L', 'F', 'C')[state]
        assert mask in ('a', 'c')
        if state == int(mask == 'c'):
            cells[i] = 2
            return 'silence'
        return 'fire'

    def replay():
        # A clears any residual without writing. The next A reveals Z.
        return sum(1 << i for i, state in enumerate(cells) if state == 2)

    return probe, replay


def cache(columns, decoding, state, probe):
    """Consume the designated positions once. State 0 doubles as start."""
    if state or not columns:
        return state
    projection = 0
    for i in columns:
        responses = probe(i, 'a'), probe(i, 'c')
        if responses == ('fire', 'fire'):
            # The first column is already marked. The retained label is 0.
            assert i == columns[0]
            return 0
        assert responses in (('silence', 'fire'), ('fire', 'silence'))
        projection |= int(responses[1] == 'silence') << i
    return decoding[projection]


def check_family(n, family):
    chosen = projections(n, family)
    columns = tuple(i for i in range(n) if (chosen >> i) & 1)
    decoding = {x & chosen: j for j, x in enumerate(family)}

    def call(i, state, probe):
        state = cache(columns, decoding, state, probe)
        return (family[state] >> i) & 1, state

    for j, x in enumerate(family):
        for first in range(n):
            probe, replay = network(n, x)
            assert replay() == 0
            answer, state = call(first, 0, probe)
            assert answer == (x >> first) & 1 and state == j
            # One conversion per selected column, identical across words.
            assert replay() == chosen
            for i in range(n):
                assert call(i, state, probe) == ((x >> i) & 1, j)
                assert replay() == chosen  # invariant for every next address


def check_cube(n, k):
    """Cache k low bits, repeatedly predict zero on each remaining bit."""
    m = 1 << k
    columns = tuple(range(k))
    decoding = {j: j for j in range(m)}

    def call(i, state, probe):
        state = cache(columns, decoding, state, probe)
        value = state
        for j in range(k, n):
            if probe(j, 'c') == 'silence':  # first error on this bit
                bit = 1
            else:
                date = probe(j, 'abc')
                assert date in ('L', 'C')
                bit = int(date == 'C')  # error paid on the first call
            value |= bit << j
        return (value >> i) & 1, state

    groups = {}
    for x in range(1 << n):
        for first in range(n):
            probe, replay = network(n, x)
            answer, state = call(first, 0, probe)
            assert answer == (x >> first) & 1 and state == (x & (m - 1))
            pattern = replay()
            assert pattern == (x | (m - 1))
            for i in range(n):
                assert call(i, state, probe) == ((x >> i) & 1, state)
                assert replay() == pattern
            groups.setdefault(pattern, set()).add(x)
    assert len(groups) == 1 << (n - k)
    assert all(len(group) == m for group in groups.values())


def check_tours(m, b):
    """Enumerate deterministic whole-tour maps on b flags and m states.

    One fixed word per map. A step may keep all flags or set any subset of
    still clear flags. Even maps that no physical reader realizes are allowed.
    """
    states = range(m * (1 << b))  # index = pattern * m + reader state
    choices = [tuple(y for y in states if (x // m) & ~(y // m) == 0)
               for x in states]
    cutoff = m * (b + 1)
    count = longest = 0
    for transition in product(*choices):
        count += 1
        visited = {}
        x = 0
        while x not in visited:
            visited[x] = len(visited)
            x = transition[x]
        length = len(visited)
        period = length - visited[x]
        assert length <= cutoff and 1 <= period <= m
        longest = max(longest, length)
        # The cycle is free. At the cutoff the last tour is already free.
        assert all(y // m == x // m for y, t in visited.items() if t >= visited[x])
        assert visited[x] < cutoff
    assert longest == cutoff
    return count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    families = cases = cubes = 0
    for n in range(1, 4):
        for size in range(1, (1 << n) + 1):
            for family in combinations(range(1 << n), size):
                check_family(n, family)
                families += 1
                cases += size
    print(f'Exact replay: {families} families, {cases} projection problems, '
          'no extra start state.')
    for n in range(1, 6):
        for k in range(n + 1):
            check_cube(n, k)
            cubes += 1
    print(f'Final replay: list size M attained in {cubes} full-cube cases.')
    pairs = ((1, 3), (2, 1), (2, 2), (3, 1))
    total = sum(check_tours(m, b) for m, b in pairs)
    print(f'Tour cutoff M(B+1): {total} monotone maps for (M,B) in {pairs}.')
