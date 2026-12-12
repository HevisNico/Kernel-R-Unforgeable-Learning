"""Finite controls for the second-term and support-extension arguments."""
from itertools import product
from math import comb
from random import Random

from check_joint_tests import anf, bits


def transversals():
    def essential(t, j):
        return any(((t >> i) ^ (t >> (i ^ (1 << j)))) & 1 for i in range(4))

    tables = [t for t in range(16) if all(essential(t, i) for i in range(2))]
    assert len(tables) == 10
    choices = [(1 << a) | (4 << b) for a, b in product(range(2), repeat=2)]
    cases = near = 0
    for t, u in product(tables, repeat=2):
        for weight in range(32):
            def value(x):
                c = (weight >> 4) ^ ((weight & x).bit_count() & 1)
                return c & (t >> (x & 3)) & (u >> (x >> 2))
            if not any(map(value, range(16))):
                continue
            b = int(bool(weight & 15))
            for pick in choices:
                # Choose a baseline accepted pair with a rejected neighbor
                # in the chosen coordinate of each block.
                base = 0
                for i, table in enumerate((t, u)):
                    axis = (pick >> (2*i)) & 3
                    cell = next(x for x in range(4)
                                if (table >> x) & 1 and not (table >> (x ^ axis)) & 1)
                    base |= cell << (2*i)
                def dist(x):
                    return bool(x & 3) + bool(x & 12)
                assert any(value(x) and dist(x ^ base) <= b for x in range(16))
                near += 1
                for anchor in range(16):
                    supports = anf([value(anchor ^ x) for x in range(16)])
                    assert min((pick & ~s).bit_count() for s in supports) <= b
                    cases += 1
    # The degree charge cannot be deleted. x times (x OR y) equals x.
    assert anf([int(bool(x & 1) and bool(x & 3)) for x in range(4)]) == [1]
    print("Weighted baselines", near, "anchored transversals", cases)


def cover_counts():
    # A missing endpoint is observed with probability 1/2. If both are
    # missing, it contributes exactly one to every transversal.
    r = 6
    choices = [sum(1 << (2*i+bit) for i, bit in enumerate(pick))
               for pick in product(range(2), repeat=r)]
    count = 0
    for missing in range(1 << (2*r)):
        both = sum((missing >> (2*i)) & 3 == 3 for i in range(r))
        single = missing.bit_count()-2*both
        freq = [0]*(r+1)
        for t in choices:
            freq[(t & missing).bit_count()] += 1
        for j in range(r+1):
            exact = comb(single, j-both) << (r-single) if both <= j <= both+single else 0
            assert freq[j] == exact
            count += 1
    # Four alternatives can each miss one endpoint of both pairs and
    # still cover every choice with zero allowed omissions.
    picks = [5, 6, 9, 10]
    assert all(any(not (t & ~a) for a in picks) for t in picks)
    assert all(a != 15 for a in picks)
    print("Transversal counts", count, "alternatives", len(picks))


def tail_accounting():
    # A formal projection with a protected support. Compute truncation,
    # cancellation and all corner differences by independent tables.
    rng = Random(829)
    tests = active = cancelled = 0
    for _ in range(160):
        n = 7
        original = [rng.randrange(1 << n) for _ in range(45)]
        original += original[:10]
        table = [sum(not (m & ~x) for m in original) & 1 for x in range(1 << n)]
        reduced = anf(table)
        assert set(reduced) == {m for m in original if original.count(m) & 1}
        cancelled += len(original)-len(reduced)
        for d in range(1, n):
            short = [m for m in reduced if m.bit_count() <= d]
            if not short:
                continue
            seed = rng.choice(short)
            k = max((m for m in short if not seed & ~m), key=int.bit_count)
            high = [m for m in reduced if m.bit_count() > d]
            for fixed in range(1 << n):
                if fixed & k:
                    continue
                corners = [fixed | sub for sub in range(1 << n) if not sub & ~k]
                assert sum(not m & ~x for x in corners for m in short) % 2 == 1
                if not any(table[x] for x in corners):
                    assert any(not k & ~m and not m & ~(fixed | k) for m in high)
                    active += 1
                tests += 1
    assert active
    print("Corner comparisons", tests, "zero cubes", active, "deleted copies", cancelled)


if __name__ == "__main__":
    transversals()
    cover_counts()
    tail_accounting()
