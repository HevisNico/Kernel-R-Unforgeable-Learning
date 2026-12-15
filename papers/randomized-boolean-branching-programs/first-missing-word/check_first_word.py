"""Finite checks for First missing words in the walk decoder.

Run with Python 3.10+ and assertions enabled. Only standard library modules.
The small models exercise the arguments, not K's asymptotic parameters.
"""

from fractions import Fraction as F
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def constants():
    # The lazy bound is (1 + 5*sqrt(2)/8)/2 < rho.
    rho = F(471, 500)
    assert (2*rho - 1)**2 > F(50, 64)
    assert rho**5 < F(3, 4)
    assert rho**48 < F(1, 16)
    assert F(5, 4)**16 > 2**5
    assert F(7, 8)**5 > F(1, 2)  # 2^(-1/5) < 7/8
    # Lower bound ln 2 by integrating the tangent to 1/x at 3/2.
    assert F(2, 3) * F(3, 2) == 1
    # Each tuple is (theta, z, q/eta, c/eta, a/eta).
    for theta, z, q, c, a in (
        (F(1, 16), F(3), F(1, 32), F(1, 128), F(15, 128)),
        (F(3, 4), F(1, 4), F(1, 32), F(3, 32), F(1, 32)),
        (F(1, 16), F(1), F(1, 2**61), F(1, 14*2**61), F(15, 14*2**61)),
    ):
        assert theta*((1+z)*c + z*q) == c
        assert z*(q+c) == a
    target = F(33, 8)
    assert 16*(F(2, 4) - F(3, 2)*F(15, 128)) > target
    assert 16*(F(5, 16)*F(39, 40) - F(3, 2)*F(1, 32)) == target
    # At v >= 8, the forced start and floor(v/4) stationary intervals
    # together fit the unclean-record budget M/40.
    assert F(1, 8) + F(1, 4) <= F(16, 40)
    assert 2**66 * (F(1, 2**60) - F(3, 2)*F(15, 14*2**61)) > target
    print("All rational margins passed.")


def neighbour(vertex, label, side):
    # Four bits in the convention of #100, check_walk.py.
    x, y = divmod(vertex, side)
    if label < 8:
        sign = -1 if label & 4 else 1
        if label & 2:
            y = (y + sign*(2*x + (label & 1))) % side
        else:
            x = (x + sign*(2*y + (label & 1))) % side
    return side*x + y


def moments():
    """Exact counts for walks containing fixed and uniform transitions."""
    cases = observations = 0
    for side in (2, 4, 8, 32):
        size = side**2
        trans = [[neighbour(i, a, side) for i in range(size)] for a in range(16)]
        assert all(sorted(t) == list(range(size)) for t in trans)
        assert trans[0][0] == 0
        # The tilted moments start at the uniform law. We track each
        # hit count as well, so all thresholds can be checked afterwards.
        for free, theta, z, scale in (
            (5, F(3, 4), F(1, 4), F(1)),
            (48, F(1, 16), F(3), F(15, 4)),
            (48, F(1, 16), F(1), F(15, 14)),
        ):
            steps = 4
            q = F(1, size)
            assert F(471, 500)**free <= theta
            mass = [[1]*size] + [[0]*size for _ in range(steps)]
            total = size
            for t in range(steps):
                # Permutations inserted between free labels and a fully
                # fixed interval before each record use no random bits.
                fixed = [((a+t)*3) % 16 for a in range(4)]
                moves = fixed + [a for i in range(free) for a in (None, (i+3*t) % 16)]
                for label in moves:
                    dest = trans if label is None else [trans[label]]
                    total *= len(dest)
                    new = [[0]*size for _ in range(steps+1)]
                    for hits in range(t+1):
                        row = new[hits]
                        prev = mass[hits]
                        for mapping in dest:
                            for src, end in enumerate(mapping):
                                row[end] += prev[src]
                    mass = new
                bad = (7*t+1) % size
                for j in reversed(range(t+1)):
                    mass[j+1][bad], mass[j][bad] = mass[j][bad], 0
                counts = [sum(row) for row in mass]
                assert sum(counts) == total
                moment = sum((1+z)**j * x for j, x in enumerate(counts))
                assert moment <= total * (1+scale*q)**(t+1)
                for j in range(t+2):
                    assert sum(counts[j:]) * (1+z)**j <= moment
                observations += 1
            cases += 1
    print(f"Margulis walks: {cases} cases, {observations} exact moment comparisons.")


def local_table(word):
    # Toy two-bit labels in chronological order. Zero and three hold.
    x = word >> 4
    a, b = word >> 2 & 3, word & 3
    return (x, x ^ (a % 3), x ^ (a % 3) ^ (b % 3))


def check_decoder():
    """Two dependent walks. Exhaust full and shortened decoder images."""
    vertices = [local_table(w) for w in range(64)]
    templates = list(product(range(4), repeat=3))
    # A test hits when all three singletons match.
    bad = {t: [w for w in range(64) if vertices[w] == t] for t in templates}
    assert max(map(len, bad.values())) == 4
    first = (0, 0, 0)
    cases = codes = lifts = escapes = 0
    for offset in range(64):
        def second(x):
            return templates[(offset + 7*vertices[x][2] + x) % 64]

        def flagged(x, y):
            return x in bad[first] or y in bad[second(x)]

        minima = []
        for width in (6, 4):
            # For width four pin the two initial bits to 00 in each walk.
            # The top bit of the code names the test. The next 'width'
            # bits describe the other walk, leaving width-2 bits for rank.
            words = range(1 << width)
            image = set()
            for code in range(1 << (2*width-1)):
                index = code % (1 << (width-2))
                tag, other = divmod(code >> (width-2), 1 << width)
                target = second(other) if tag else first
                subset = [v for v in bad[target] if v in words]
                assert len(subset) <= 1 << (width-2)
                if index >= len(subset):
                    image.add((0, 0))
                elif tag == 0:
                    image.add((subset[index], other))
                else:
                    image.add((other, subset[index]))
                codes += 1
            assert image == {(x, y) for x in words for y in words if flagged(x, y)}
            x = min(v for v in words if v not in bad[first])
            y = min(v for v in words if v not in bad[second(x)])
            assert (x, y) == min(pair for pair in product(words, repeat=2)
                                 if pair not in image)
            minima.append((x, y))
        assert minima[0] == minima[1]
        # Drop the first test, pin its entire walk to zero and keep
        # the initial vertex of the second walk fixed. Rank the second
        # test's completions in two bits, defaulting to zero.
        bad_y = [v for v in bad[second(0)] if v < 16]
        assert len(bad_y) <= 4
        restricted = {bad_y[i] if i < len(bad_y) else 0 for i in range(4)}
        assert len(restricted) < 16
        for y in range(16):
            assert (0, y) in image  # The width-four full decoder above.
            if y not in restricted:
                assert vertices[y] != second(0)
                escapes += 1
            lifts += 1
        cases += 1
    print(f"Dependent walks: {cases} exact minima, {codes:,} descriptions.")
    print(f"Discarded test: {lifts:,} lifts in the original image, {escapes:,} restricted escapes.")


def check_faces():
    # Each record is a two-block partition of the coordinates. We test
    # every ordered pair of partitions for the nonzero part of the walk.
    # For even n, a largest block contains a set of size n/2.
    count = 0
    n, k = 6, 3
    faces = [x for x in range(1 << n) if x.bit_count() == k]
    # For k=3 and B=2 the permitted counts are 1 and 2.
    assert 4 < k**5 < 4*2**10  # ceiling of sqrt(k)*2^(-1/5) is two here
    tail = F(comb(n//2, 3), comb(n, k))
    misses = []
    for part in range(1 << n):
        hits = [int((part & face).bit_count() not in (1, 2)) for face in faces]
        assert sum(hits) >= len(faces)*tail
        misses.append(hits)
    for a, b in product(misses, repeat=2):
        for runs in range(5):
            peak = max(runs + u + v for u, v in zip(a, b))
            length = runs + 2
            # Every surviving integer threshold is at least peak + 1.
            assert runs * (1-tail) <= peak - length*tail
            count += 1
    print(f"Partition averaging: {count:,} stationary-prefix cases.")


def check_reserved_codes():
    # All predicates R(u,v) on two existential and two universal bits.
    # Arity 11 -> 12. Original valid codes produce words ending in 0000.
    # Reserve tag 1. Its payload is (mode, u, v, suffix, padding).
    A, d = 12, 4
    suffix = A-d-3
    original = sum(1 << i for i in range(0, 1 << A, 16))
    masks = [0]*16
    for code in range(1 << 10):
        data = code >> (10 - 5 - suffix)
        name, tail = divmod(data, 1 << suffix)
        mode, relation = divmod(name, 16)
        u = relation >> 2
        if mode == 0:
            masks[relation] |= 1 << ((u << suffix) | tail)
    assert all(mask.bit_count() == 1 << suffix for mask in masks)
    for failures in range(1 << 16):
        image = original
        for bit, mask in enumerate(masks):
            if (failures >> bit) & 1:
                image |= mask
        least = ((image + 1) & ~image).bit_length() - 1
        expected = min([u for u in range(4) if not ((failures >> (4*u)) & 15)] + [4])
        assert (least >> suffix) == expected
        assert (least & ((1 << suffix)-1)) == 1
    print("Reserved codes: 65,536 quantified relations.")


if __name__ == "__main__":
    constants()
    moments()
    check_decoder()
    check_faces()
    check_reserved_codes()
    print("All first-word checks passed.")
