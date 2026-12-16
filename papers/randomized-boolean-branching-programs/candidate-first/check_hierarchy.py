"""Small independent checks for hierarchy.tex. Run with Python 3.10+.

The tiny examples verify identities and timing, not the asymptotic thresholds.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from random import Random

from check_rank import dot, ev, ker, on, rank, span


def table():
    """The three nonzero columns of F_2^2 occur twice each."""
    rows = (0b101101, 0b110110)
    seen = 0
    for face in product((-1, 0, 1), repeat=6):
        dim = face.count(-1)
        if dim < 3:
            continue
        outcomes = Counter(ev(rows, x) for x in range(64)
                           if all(b == -1 or (x >> i) & 1 == b
                                  for i, b in enumerate(face)))
        assert outcomes == {y: 1 << (dim - 2) for y in range(4)}
        seen += 1
    assert seen == 233
    print(f"The two-bit table is uniform on all {seen} faces of dimension at least three.")


def conditioned_tags():
    """Exhaust a three-bit table in each of three blocks on every face."""
    # The first bit of the table selects one of the two remaining blocks.
    count = 0
    nonempty = 0
    for fixed in product((-1, 0, 1), repeat=9):
        buckets = Counter()
        base = sum(1 << i for i, v in enumerate(fixed) if v == 1)
        missing = [1 << i for i, v in enumerate(fixed) if v == -1]
        for offset in span(missing):
            x = base ^ offset
            address = dot(3, x)
            other = x >> (3 + 3*address)
            buckets[address, dot(6, x) ^ dot(6, other)] += 1
        for address in range(2):
            c0, c1 = (buckets[address, t] for t in (0, 1))
            if c0 + c1 == 0:
                continue
            nonempty += 1
            j = 3 + 3*address
            if max(fixed[:3].count(-1), fixed[j:j+3].count(-1)) >= 2:
                assert c0 == c1
                count += 1
    print(f"Tag counts agree in all {count} eligible slices out of {nonempty} nonempty ones.")


def pointer(x, depth):
    address = 0
    for i in range(depth):
        address = (x >> (0 if i == 0 else 2*i - 1 + address)) & 1
    return address


def best(depth, rounds):
    """Optimize each candidate's positive excess over all batch trees."""
    n = 2*depth - 1
    size = 1 << n

    @lru_cache(None)
    def score(y, mask, fixed, q):
        need = depth - mask.bit_count()
        if need == 0:
            points = [x for x in range(size) if x & mask == fixed]
            count = sum(pointer(x, depth) == y for x in points)
            return max(2*count - len(points), 0)
        unused = [i for i in range(n) if (mask >> i) & 1 == 0]
        ans = 0
        for width in range(need if q == 1 else 1, need + 1):
            for batch in combinations(unused, width):
                added = sum(1 << i for i in batch)
                subtotal = 0
                for bits in product((0, 1), repeat=width):
                    replies = sum(b << i for b, i in zip(bits, batch))
                    subtotal += score(y, mask | added, fixed | replies, q - 1)
                ans = max(ans, subtotal)
        return ans

    return Fraction(sum(score(y, 0, 0, rounds) for y in (0, 1)), 2*size)


def direct_two_rounds():
    """Enumerate all policies with three reads on the five-bit pointer."""
    opt = [0, 0]
    policies = 0
    for w in (1, 2, 3):
        for first in combinations(range(5), w):
            second = list(combinations(sorted(set(range(5)) - set(first)), 3-w))
            for branches in product(second, repeat=1 << w):
                counts = Counter()
                for x in range(32):
                    a = sum(((x >> i) & 1) << j for j, i in enumerate(first))
                    b = tuple((x >> i) & 1 for i in branches[a])
                    counts[a, b, pointer(x, 3)] += 1
                leaves = {(a, b) for a, b, _ in counts}
                for y in (0, 1):
                    score = sum(max(counts[a, b, y] - counts[a, b, 1-y], 0)
                                for a, b in leaves)
                    opt[y] = max(opt[y], score)
                policies += 1
    value = Fraction(sum(opt), 64)
    assert value == best(3, 2)
    print(f"The best of {policies} two-round policies on five bits has advantage {value}.")


def pointers():
    for depth in (2, 3, 4):
        values = [best(depth, q) for q in range(1, depth+1)]
        assert values == sorted(values)
        assert values[-2] < values[-1] == Fraction(1, 2)
        print(f"Pointer on {2*depth-1} bits with {depth} reads, by round count, "
              + ", ".join(map(str, values)))


def timing():
    """Enumerate ready times and test each possible adjacent crossing."""
    count = 0
    for q in range(1, 6):
        for times in product(range(1, q+1), repeat=q+1):
            # For each crossing, the earlier layer is unready just before
            # the later layer's batch and the inversion has a witness.
            pairs = [(i, j) for i in range(1, q+1) for j in range(1, q+1)
                     if times[i] == j and times[i-1] > j-1]
            assert pairs
            count += 1
    print(f"All {count} readiness schedules have an adjacent crossing.")


def slices():
    """Test full rank on a restricted direction against exact slice counts."""
    rng = Random(107)
    cases = good = 0
    for _ in range(96):
        free = rng.sample(range(8), 6)
        H = [rng.randrange(256)]
        A = [rng.randrange(256) for _ in range(2)]
        for row in range(32):
            R = [row, rng.randrange(256)]
            equations = H + R + [1 << i for i in range(8) if i not in free]
            V = ker(equations, 8)
            counts = Counter((ev(equations, x), ev(A, x)) for x in range(256))
            full = on(A, V) == 2
            assert full == (len(counts) == 4 * (1 << rank(equations)))
            if full:
                assert set(counts.values()) == {1 << (len(V) - 2)}
                good += 1
            cases += 1
    assert 0 < good < cases
    print(f"All {cases} slice rank checks agree with counts, including {good} onto maps.")


def parity_runs():
    """A parity reply changes the second batch and the next parity mask."""
    rng = Random(108)
    total = 0
    for _ in range(32):
        masks = [0] + [rng.randrange(64) for _ in range(7)]
        for y in range(4):
            def run(x, supplied=None):
                a = x & 1
                row = masks[2*y + a]
                u = dot(row, x) if supplied is None else supplied[0]
                i = 1 + ((a + 2*u + y) % 5)
                c = (x >> i) & 1
                other = masks[(y + u + 2*c) % 8]
                v = dot(other, x) if supplied is None else supplied[1]
                accept = ((a + u + c + v + y) & 1) == 0
                return accept, (row, other), (0, i), (a, c), (u, v)

            for x in range(64):
                actual = run(x)
                for origin in (0, 19, 42, 63):
                    kept = []
                    for answers in product(range(2), repeat=2):
                        record = run(x, answers)
                        rows = record[1]
                        shifted = tuple(z ^ dot(row, origin) for z, row in zip(answers, rows))
                        if tuple(dot(row, x ^ origin) for row in rows) == shifted:
                            kept.append(record)
                    assert kept == [actual]
                    total += 1
    print(f"All {total} translated inputs have exactly one consistent parity run.")


def annihilators():
    checked = 0
    for length in range(4):
        for rows in product(range(32), repeat=length):
            W = ker(rows, 5)
            assert len(W) >= 2
            assert all(ev(W[:2], word) == 0 for word in rows)
            assert sum(ev(W[:2], word) == 0 for word in span([1, 2, 4, 8, 16])) == 8
            checked += 1
    print(f"All {checked} lists admit two independent masks with ideal success 1/4.")


if __name__ == "__main__":
    table()
    direct_two_rounds()
    pointers()
    conditioned_tags()
    timing()
    slices()
    parity_runs()
    annihilators()

