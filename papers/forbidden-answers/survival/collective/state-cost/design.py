"""Finite checks for 'Can we design the family before choosing an index?'

Use Python 3.10 or later with assertions enabled. These are finite checks
of stated steps, not an enumeration of the asymptotic construction.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb


def ceil_ratio(x, y):
    return (x + y - 1) // y


def actual_constants():
    # The three cases for choosing the distribution of a mask.
    assert min(3*2729, 8190, 2*5459) >= 8000
    assert F(1, 49999) < F(1, 48000)

    def discard(d, den):
        return F(2**49 * comb(16, 17-d), den**(17-d))

    assert discard(12, 8000)**2 < F(1, 2**7)
    assert discard(10, 8000) < F(1, 2**28)
    for d, e in ((13, 2), (12, 16), (10, 46)):
        assert discard(d, 48000) < F(1, 2**e)

    # log2(1+x) <= 2x. Bound all but the vanishing independence correction.
    assert (2*3 + 37) * 2**71 < 2**80
    assert F(5, 2**18) + F(8, 2**30) < F(1, 50000)
    assert 8 * 2 * 50000 < 2**90
    assert 3 * 2**75 * 2**16 <= 16 * 2**89
    print("Original constants: 3 mask bounds, 5 discard bounds and both label budgets")

    # Count the needed columns. Prove the reach targets by integer exponents.
    for u in range(1025):
        a, b = ceil_ratio(4*u, 7), ceil_ratio(5*u, 14)
        assert 14*(a+b-2) <= 13*u and 7*a >= 4*u and 28*b >= 10*u
        c, d, e = ceil_ratio(u, 2), ceil_ratio(u, 8), ceil_ratio(u, 4)
        assert 8*(c+d+e-3) <= 7*u
        assert 2*c >= u and 16*d >= 2*u and 46*e >= 10*u
        if u >= 112:
            assert max(a+b, c+d+e) + 80 <= u + 74
    print("Retry schedules: 1,025 scales for each of the two exponents")


def greedy(sets):
    covered, prefix, increments = set(), [], []
    for _ in range(len(sets) + 1):
        more = max((s - covered for s in sets), key=len)
        prefix.append(covered)
        increments.append(len(more))
        covered = covered | more
    assert sum(increments) == len(set.union(*sets))
    assert increments == sorted(increments, reverse=True)
    return prefix, increments


def retry_trials():
    # Three masks. Each order exposes a subset of the first three tables.
    # Check every column for simultaneous translated comparisons.
    tests = dyadic = 0
    masks = (0, 1, 2, 3)
    shifts = (0, 1)
    subsets = [{x for x in range(3) if v >> x & 1} for v in range(8)]
    for sets in product(subsets, repeat=3):
        prefix, inc = greedy(sets)
        for c in (0, 1, 2, 3):
            mass = sum(2**u * inc[r] for u in range(8)
                       if (r := ceil_ratio(2**u, 2**c)) < len(inc))
            assert mass <= 4 * (2**c) * sum(inc)
            dyadic += 1
        for r, covered in enumerate(prefix):
            for d in (2, 3):
                discard = 0
                misses = [0] * len(sets)
                for col in product(masks, repeat=3):
                    pairs = [[x ^ shift for x in col] for shift in shifts]
                    if any(sum(x not in covered for x in row) < d for row in pairs):
                        discard += 1
                    else:
                        for i, bad in enumerate(sets):
                            misses[i] += any(all(x in bad for x in row) for row in pairs)
                assert discard <= 2 * comb(3, 4-d) * len(covered)**(4-d) * 4**(d-1)
                for miss in misses:
                    assert miss <= 2 * comb(3, d) * inc[r]**d * 4**(3-d)
                    tests += 1
    print("Shared columns:", tests, "order bounds,", dyadic, "dyadic sums")


def potential():
    tests = final = 0
    for bits in range(256):
        counts = [bits >> i & 1 for i in range(8)]
        for _ in range(4):
            phi = sum(4**n for n in counts)
            options = []
            for v in range(8):
                rows = [counts[i] + counts[i ^ v] for i in range(8)]
                value = sum(4**n for n in rows)
                options.append((value, rows))
            assert sum(opt[0] for opt in options) == phi**2
            # Condition the next column to be uniform on a subset.
            for sub in range(1, 256):
                chosen = [opt[0] for j, opt in enumerate(options) if sub >> j & 1]
                assert F(sum(chosen), 8 * len(chosen)) <= F(8, len(chosen)) * F(phi, 8)**2
                tests += 1
            val, counts = min(options)
            for x in counts:
                assert 4**x <= val
                final += 1
    print("Base four:", tests, "restricted draws,", final, "translate checks")


def obstruction():
    # Two class bits and three one-bit target fields.
    triples = classes = 0
    for c in range(4):
        for words in product(range(8), repeat=3):
            masks = [(c << 3) | x for x in words]
            translated = (c << 3) | sum(v & (1 << i) for i, v in enumerate(words))
            for i, x in enumerate(masks):
                y = x ^ translated
                assert (y >> 3) == 0 and not y & (1 << i)
            triples += 1
    for fields in combinations_with_replacement(range(4), 16):
        assert max(fields.count(c) for c in range(4)) >= 4
        classes += 1
    print("Three blocked positions:", triples, "triples,", classes, "class multisets")


def special_profiles():
    # Use one distinct translation orbit of three-element sets per high field.
    used = set()
    special = set()
    hi = 0
    for triple in combinations(range(16), 3):
        key = frozenset(triple)
        if key in used:
            continue
        orbit = {frozenset(x ^ u for x in triple) for u in range(16)}
        assert len(orbit) == 16
        used |= orbit
        special.update(16*hi + a for a in triple)
        hi += 1
        if hi == 16:
            return special
    raise AssertionError("too few orbits")


def comparison_graphs():
    # Abstract two-block message experiment. Four ordinary orders and one
    # exceptional order, with a default message per table and two spare
    # labels per reserved table. All translates are the low four bits.
    special = special_profiles()
    reserved = special | {x for x in range(256) if x % 16 < 4}
    extra = {x: 256 + 2*i for i, x in enumerate(sorted(reserved))}
    assert max(extra.values()) + 1 < 512

    def msg(t, order, block):
        active = t in special if order == 4 else t % 16 == order
        return extra[t] + block if active else t

    def changes(t, order):
        return msg(t, order, 0) != msg(t, order, 1)

    decoded = {}
    for t, order, block in product(range(256), range(5), range(2)):
        assert decoded.setdefault(msg(t, order, block), t) == t
    profiles = [tuple(changes(x ^ u, j) for u in range(16) for j in range(5))
                for x in range(256)]
    assert len(set(profiles)) == 256

    def count(family):
        columns = [family(z)[i] for i in range(2) for z in (1, 2)]
        span = {0}
        for col in columns:
            span |= {x ^ col for x in span}
        assert len(span) == 16
        leaves = [profiles[x] for z in (1, 2, 3) for x in family(z)]
        assert len(set(leaves)) == 6
        # The best early choice may see u and the full oracle in this toy.
        def fail(z, u, order):
            return all(changes(x, order) or changes(x ^ u, order) for x in family(z))
        return sum(min(sum(fail(z, u, j) for j in range(5)) for z in range(4))
                   for u in range(16))

    hard = count(lambda z: (z | (z << 4), z | (z << 6)))
    easy = count(lambda z: (z, z << 2))
    assert hard >= 16 and easy < hard
    print("Two graphs: 256 profiles, 3 disjoint two-leaf stars each")
    print("Optimal misses over 80 toy inputs:", hard, "with shared keys,", easy, "with separate keys")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    actual_constants()
    retry_trials()
    potential()
    obstruction()
    comparison_graphs()

