"""Ordered product hosts with one prescribed fiber of size 4^b."""

from collections import defaultdict
from itertools import combinations, permutations, product
from math import comb, gcd


def make_host(b, k, v):
    """Use one ordering per k-subset of blocks. An entry i denotes block (x_i,y_i)."""
    assert k >= 7 and gcd(k, 30) == 1 and b >= 2 * k + 2
    assert 3 * b - 2 <= v <= comb(b, k)
    blocks = range(b)
    windows = [tuple((i + j) % b for j in range(k)) for i in blocks]
    taken = set(map(frozenset, windows))
    pairs = []
    for i in range(1, b):
        for tail in combinations([j for j in blocks if j not in (0, i)], k - 1):
            supports = [frozenset((j,) + tail) for j in (0, i)]
            if taken.isdisjoint(supports):
                taken.update(supports)
                pairs.append(((0,) + tail, (i,) + tail))
                break
        else:
            raise AssertionError("no fresh shared suffix")
    forward = [record for pair in pairs for record in pair]
    for support in combinations(blocks, k):
        if len(taken) == v:
            break
        if frozenset(support) not in taken:
            forward.append(support)
            taken.add(frozenset(support))
    assert len(taken) == len(forward) + b == v
    return forward, windows


def physical(order, flip):
    result = []
    for j in order:
        x = 2 * j
        result.extend((x + 1, x) if flip and j == order[0] else (x, x + 1))
    return tuple(result)


def group_table():
    group = [p for p in permutations(range(5))
             if sum(x > y for i, x in enumerate(p) for y in p[i + 1:]) % 2 == 0]
    assert len(group) == 60
    num = {p: i for i, p in enumerate(group)}
    mul = [[num[tuple(p[i] for i in q)] for q in group] for p in group]
    return mul, num


def check_pairs():
    mul, num = group_table()

    def word(xs):
        a = 0
        for x in xs:
            a = mul[a][x]
        return a

    # (01)(23) and (02)(13), both fixing 4.
    a = num[(1, 0, 3, 2, 4)]
    c = num[(2, 3, 0, 1, 4)]
    assert a != c and mul[a][c] == mul[c][a] and mul[a][a] == mul[c][c] == 0
    fibers = defaultdict(list)
    for x, y in product(range(60), repeat=2):
        fibers[mul[x][y], mul[y][x]].append((x, y))
    assert set(map(len, fibers.values())) == {3, 4, 5, 60}
    block = fibers[a, c]
    assert len(block) == len({x for x, y in block}) == len({y for x, y in block}) == 4
    for x, y in block:
        other = (word([a, x, a]), word([a, y, a]))
        assert other in block and other != (x, y)
    print("A5: 3600 ordered pairs, fiber sizes 3,4,5,60, two swaps on the four choices")

    b, k, v = 16, 7, 16**3
    forward, windows = make_host(b, k, v)
    words = [physical(order, False) for order in forward]
    words += [physical(order, True) for order in windows]
    assert len(set(map(frozenset, words))) == v
    assert all(len(set(row)) == 2 * k for row in words)
    # Equal outputs on each pair of these rows force all forward products equal.
    for i in range(1, b):
        ref, test = words[2 * (i - 1):2 * i]
        assert ref[:2] == (0, 1) and test[:2] == (2 * i, 2 * i + 1)
        assert ref[2:] == test[2:]
    assert [p for p in range(60) if word([p] * k) == a] == [a]
    assert [p for p in range(60) if word([p] + [a] * (k - 1)) == c] == [c]
    # Check the physical encoding as well as the factorized count.
    for offset in range(4):
        z = [letter for j in range(b) for letter in block[(offset + j) % 4]]
        assert [word(z[i] for i in row) for row in words] == [a] * len(forward) + [c] * b
    print(f"b={b}, k={k}: {v} distinct supports, {2 * b} letters,"
          f" {len(block)**b} histories by factorization, {3**b} after one exclusion per block")

    # Directly enumerate the product fiber on four blocks.
    histories = list(product(block, repeat=4))
    for mask in range(15):
        cells = defaultdict(int)
        for history in histories:
            cells[tuple(pair for i, pair in enumerate(history) if mask >> i & 1)] += 1
        assert set(cells.values()) == {4 ** (4 - mask.bit_count())}
    assert sum(block[0] not in history for history in histories) == 81
    print("Four blocks: all 15 proper block projections have even cells, 81 histories retained")
