"""Independent finite tests for the 60-way control on the original host."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


def rank(rows):
    pivots = {}
    for value in rows:
        while value:
            j = value.bit_length()
            if j not in pivots:
                pivots[j] = value
                break
            value ^= pivots[j]
    return len(pivots)


def check_readout():
    fibers = [[], []]
    cases = 0
    for bits in product(range(2), repeat=8):
        a, b, c, p, q, r, v, w = bits
        gadget = (a*b*c) ^ (a*p) ^ (b*q) ^ (c*r) ^ (v*w)
        row = [1, *bits, *(x*y for x, y in combinations(bits, 2))]
        fibers[gadget].append(sum(t << j for j, t in enumerate(row)))
        for flag, t in product(range(2), repeat=2):
            aa, ab, ac, av = [flag*x for x in (a, b, c, v)]
            last = aa*b
            result = (flag*t) ^ (last*c) ^ (aa*p) ^ (ab*q) ^ (ac*r) ^ (av*w)
            assert result == (flag & (t ^ gadget))
            cases += 1
    ranks = [(len(f), rank(f)) for f in fibers]
    assert ranks == [(136, 37), (120, 37)]
    assert {(i % 30, j) for i in range(32) for j in range(2)} == set(product(range(30), range(2)))
    print("Final readout cases", cases, "fiber sizes and ranks", ranks)
    signs = Counter((a-b)*(c-d)*(e-f) for a, b, c, d, e, f in product(range(2), repeat=6))
    assert signs == {0: 56, 1: 4, -1: 4}
    print("Triple differences at -1, 0, 1", [signs[i] for i in (-1, 0, 1)])


def check_density():
    p = Fraction(13, 15)**6
    assert 0 < p < Fraction(1, 2)
    weight = (Fraction(1), -p/(1-p))
    checks = 0
    for size in (2, 4, 6):
        base, adjusted = {}, {}
        for flags in product(range(2), repeat=size):
            mass, value = Fraction(1), Fraction(1)
            for flag in flags:
                mass *= (1-p if flag else p)
                value *= weight[flag]
            w = 1 - value
            assert 0 <= w <= 2 and (w == 0) == (sum(flags) == 0)
            base[flags], adjusted[flags] = mass, mass*w
        assert sum(adjusted.values()) == 1
        assert sum(abs(base[x]-adjusted[x]) for x in base) == (2*p)**size
        # All proper projections preserve their complete probability tables.
        for mask in range((1 << size)-1):
            delta = Counter()
            for flags in base:
                key = tuple(v for j, v in enumerate(flags) if mask >> j & 1)
                delta[key] += adjusted[flags] - base[flags]
            assert all(v == 0 for v in delta.values())
            checks += len(delta)
    print("Exact reweighting, projected masses", checks)


def check_orbits():
    group = [p for p in permutations(range(5))
             if sum(a > b for a, b in combinations(p, 2)) % 2 == 0]
    assert len(group) == 60 and group[0] == tuple(range(5))
    mult = [[group.index(tuple(a[j] for j in b)) for b in group] for a in group]
    inv = [row.index(0) for row in mult]
    action = [[mult[mult[s][x]][inv[s]] for x in range(60)] for s in range(60)]

    def order(x):
        y = x
        for i in range(1, 61):
            if y == 0:
                return i
            y = mult[y][x]
        raise AssertionError("Invalid group order")

    threes = [x for x in range(60) if order(x) == 3]
    fives = [x for x in range(60) if order(x) == 5]
    assert (len(threes), len(fives)) == (20, 24)
    assert Fraction(len(threes)*len(fives), 60**2) == Fraction(2, 15)

    def conjugate(s, word):
        return tuple(action[s][x] for x in word)

    def orbit(word):
        return {conjugate(s, word) for s in range(60)}

    def test_free_orbit(word):
        canonical = min(orbit(word))
        anchors = {conjugate(s, canonical): s for s in range(60)}
        assert len(anchors) == 60
        # The label of a canonicalized tuple is constant along its orbit.
        for s in range(60):
            image = conjugate(s, word)
            a = anchors[image]
            assert a == mult[s][anchors[word]]
            assert conjugate(inv[a], image) == canonical
        for fixed in range(60):
            assert {mult[a][fixed] for a in anchors.values()} == set(range(60))
        return set(anchors)

    remaining = set(product(threes, fives))
    orbits = 0
    while remaining:
        current = test_free_orbit(min(remaining))
        assert current <= remaining
        remaining -= current
        orbits += 1
    assert orbits == 8
    # Failed trial pairs, but a free action on the full tuple.
    fallback = tuple(x for x in range(60) for _ in range(2))
    test_free_orbit(fallback)
    print("Successful pairs 480, free orbits", orbits, "fallback orbit 60")

    # psi(u, v) = (2u + v) XOR 1 sends (0,1) to the identity index.
    checks = 0
    for a, offset, bit in product(range(60), range(30), range(2)):
        labels = []
        for symbol in action[inv[a]]:
            u, v = divmod(symbol, 2)
            label = (2*((u + offset) % 30) + (v ^ bit)) ^ 1
            labels.append(mult[a][label])
        assert sorted(labels) == list(range(60))
        checks += len(labels)
    print("Conjugated mask evaluations", checks)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_readout()
    check_density()
    check_orbits()
