"""Independent finite checks for Exponential sparsity for the true pivot."""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb
from random import Random


def compose(p, q):
    return tuple(p[j] for j in q)


def check_group():
    group = [p for p in permutations(range(5))
             if sum(a > b for a, b in combinations(p, 2)) % 2 == 0]
    e, h = tuple(range(5)), (1, 2, 0, 3, 4)
    cyclic = [e, h, compose(h, h)]
    assert len(group) == 60 and compose(cyclic[-1], h) == e
    shifted = {x: compose(x, h) for x in cyclic}
    count = 0
    for word in product(cyclic, repeat=9):
        x = y = e
        for g in word:
            x, y = compose(x, g), compose(y, shifted[g])
        assert x == y
        count += 1
    translates = {frozenset(compose(compose(a, x), b) for x in cyclic)
                  for a, b in product(group, repeat=2)}
    assert count == 19683 and len(translates) == 200
    assert all(len(s) == 3 for s in translates)
    assert all(not any(s <= set(pair) for s in translates)
               for pair in combinations(group, 2))
    print("Cyclic collisions", count, "distinct translates", len(translates))


def check_families():
    # Replay the disjoint-set and hitting-set steps on overlapping supports.
    rng = Random(7103)
    steps = 0
    for _ in range(1500):
        width = rng.randrange(1, 10)
        universe = range(rng.randrange(width, 70))
        family = [set(rng.sample(universe, rng.randint(1, width)))
                  for _ in range(rng.randrange(1, 40))]
        while family:
            support = set().union(*family)
            hit = set()
            count = 0
            for row in family:
                if row.isdisjoint(hit):
                    hit.update(row)
                    count += 1
            assert len(hit) <= width * count
            assert all(row & hit for row in family)
            family = [row - hit for row in family if row - hit]
            assert set().union(*family) == support - hit
            width -= 1
            assert all(len(row) <= width for row in family)
            steps += 1
    print("Intersecting families 1500, reduction steps", steps)


def check_packets():
    count = 0
    for k in range(11):
        a = 1 << k
        for j in range(a):
            assert comb(2*a - 1 - j, a - j) % 2 == (j == 0)
            count += 1
    assert count == 2047
    rng = Random(1317)
    paths = 0
    for power in range(6):
        r = 1 << power
        for degree, pin in product(range(r), (0, 1)):
            a = 1 << degree.bit_length()
            size = r // a
            assert a > degree and a * size == r
            frozen = [g for g in range(3) for _ in range(r)]
            word = [(g + pin) % 3 for g in frozen] + [pin]*(117*r)
            free = list(range(3*r, 120*r))
            targets = [g for g in range(3) if g != pin] + list(range(3, 60))*2
            assert len(targets) == 116
            for target in targets:
                assert len(free) >= (2*a - 1)*size
                packets = rng.sample(free, (2*a - 1)*size)
                chosen = rng.sample(range(2*a - 1), a)
                change = {packets[i*size+j] for i in chosen for j in range(size)}
                assert len(change) == r
                for i in change:
                    assert word[i] == pin
                    word[i] = target
                free = [i for i in free if i not in change]
            assert word[0] == pin and len(free) == r
            assert Counter(word) == {g: 2*r for g in range(60)}
            paths += 1
    assert paths == 126
    print("Packet parities", count, "balanced paths", paths)


def check_tree():
    # A three-letter analogue with R = a = 4. The frozen part already
    # supplies four copies of each letter. The free reference is all zero.
    leaves = []
    for first in combinations(range(7), 4):
        remaining = [i for i in range(12) if i not in first]
        for second in combinations(remaining[:7], 4):
            leaf = tuple(1 if i in first else 2 if i in second else 0 for i in range(12))
            assert Counter(leaf) == {0: 4, 1: 4, 2: 4}
            leaves.append(leaf)
    assert len(leaves) == 1225
    # Bit j encodes the evaluation on leaf j. Every nonconstant anchored
    # monomial through degree three must sum to its value zero at the reference.
    indicators = [[sum((leaf[i] == g) << j for j, leaf in enumerate(leaves))
                   for g in (1, 2)] for i in range(12)]
    full = (1 << len(leaves)) - 1
    assert full.bit_count() % 2 == 1
    tests = 0
    for degree in (1, 2, 3):
        for subset in combinations(indicators, degree):
            for monomial in product(*subset):
                values = full
                for v in monomial:
                    values &= v
                assert values.bit_count() % 2 == 0
                tests += 1
    assert tests == 2048
    # At degree four the first four packets can all change in just one
    # first-stage choice. Its 35 descendants give a nonzero parity.
    bad = full
    for i in range(4):
        bad &= indicators[i][0]
    assert bad.bit_count() == 35
    print("Parity tree", len(leaves), "leaves", tests, "monomials, degree-four witness 35")


def check_signatures():
    evaluations = [sum((x & m == m) << x for x in range(16)) for m in range(16)]
    sizes = [17]*4
    for support in range(1, 1 << 16, 2):
        for degree in range(4):
            if any((support & y).bit_count() % 2 for m, y in enumerate(evaluations)
                   if m.bit_count() == degree):
                break
            sizes[degree] = min(sizes[degree], support.bit_count())
    assert sizes == [2, 4, 8, 16]
    print("Signature minima", sizes)


def check_prefix():
    # Expand the AND of 14 complemented switch bits in the squarefree basis.
    terms = {0, 1}
    for j in range(1, 14):
        terms ^= {m | (1 << j) for m in terms}
        assert max(m.bit_count() for m in terms) == j + 1
    assert terms == set(range(1 << 14))
    print("Switch products 13, nonzero monomials", len(terms))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_group()
    check_families()
    check_packets()
    check_tree()
    check_signatures()
    check_prefix()
