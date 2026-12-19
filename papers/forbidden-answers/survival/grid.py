"""Check the width-three family used to isolate independent witness bits."""

from itertools import combinations, product
from math import comb


def one_choice(r):
    """Check a selector and its prefix wires by complete local enumeration."""
    choices = []
    for bits in product((False, True), repeat=2*r-1):
        chosen = bits[:r]
        prefix = (bits[0],) + bits[r:]
        if not prefix[-1] or any(a and b for a, b in combinations(chosen, 2)):
            continue
        if all(prefix[i] == (prefix[i-1] or chosen[i]) for i in range(1, r)):
            choices.append(chosen.index(True))
    assert sorted(choices) == list(range(r))


def cells(r, rows, cols):
    """Hold the six selectors fixed. Enumerate both values of every local wire."""
    points = []
    for i in range(r):
        first, second, third = (u == i for u in rows)
        helper, = [h for h in (False, True) if h == (first or second)]
        for j in range(r):
            feasible = []
            for x in (False, True):
                # If x is selected, its row must be named.
                if x and not (helper or third):
                    continue
                # A slot naming row i equates every bit of that row with
                # the corresponding bit of its column selector.
                if all(u != i or x == (v == j) for u, v in zip(rows, cols)):
                    feasible.append(x)
            value, = feasible
            if value:
                points.append(i*r + j)
    return tuple(points)


def check_grid(r):
    one_choice(r)
    words = []
    for rows in product(range(r), repeat=3):
        if not rows[0] < rows[1] < rows[2]:
            continue
        for cols in product(range(r), repeat=3):
            word = cells(r, rows, cols)
            assert word == tuple(a*r + b for a, b in zip(rows, cols))
            words.append(word)
    t = comb(r, 3) * r**3
    assert len(set(words)) == len(words) == t
    # Bit j says that witness j sets this grid coordinate to one.
    sets = [0] * (r*r)
    for j, word in enumerate(words):
        for point in word:
            sets[point] |= 1 << j
    for j, (a, b, c) in enumerate(words):
        assert sets[a] & sets[b] & sets[c] == 1 << j
    print(f"grid r={r}: variables={r*r + 6*(2*r-1) + r}, "
          f"witnesses={t}, singleton exclusions={t}")
    return sets, words
