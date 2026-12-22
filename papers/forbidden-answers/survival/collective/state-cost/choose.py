"""Finite checks for 'When must the order be known?'

Run python3 -B choose.py with assertions enabled, Python 3.10 or later.
All probabilities below are computed exactly. The examples use toy sizes.
"""
from fractions import Fraction as F
from itertools import permutations, product
from math import prod


def prefixes(bad):
    covered = set()
    union = set.union(*bad)
    result = [covered]
    for r in range(len(bad) + 1):
        extra = max((order - covered for order in bad), key=len)
        assert len(extra) * (r + 1) <= len(union)
        covered = covered | extra
        result.append(covered)
    assert covered == union
    return result


def two_ends(s, shift):
    return s | {x ^ shift for x in s}


def retries(bad, shift, budget, size):
    """Count masks exactly, working back from the untested fallback."""
    cover = prefixes(bad)
    stages = []
    r = budget
    while r:
        stages.append(two_ends(cover[min(r, len(bad))], shift))
        r //= 2
    for order in bad:
        failed = two_ends(order, shift)
        num, den = len(failed), size
        for rejected in reversed(stages):
            num = len(failed - rejected) * den + len(rejected) * num
            den *= size
        yield F(num, den)


def greedy():
    # Three orders with bad sets contained in four tables out of 128.
    subsets = [{x for x in range(4) if bits >> x & 1} for bits in range(16)]
    tests = 0
    worst = F(0)
    for bad in product(subsets, repeat=3):
        # Shifts >= 4 act identically on cardinalities by disjointness.
        for shift in range(5):
            for budget in (1, 2, 3, 7, 10, 16):
                for miss in retries(bad, shift, budget, 128):
                    assert miss * (budget + 1) <= 1
                    worst = max(worst, miss)
                    tests += 1
    print("Greedy retries:", tests, "order checks, largest miss", worst)

    # Independently enumerate the actual choices, including the fallback.
    bad = ({0, 1}, {2}, {3})
    shift, size = 1, 8
    for order, expected in zip(bad, retries(bad, shift, 2, size)):
        misses = 0
        for a, b, fallback in product(range(size), repeat=3):
            use = fallback
            for mask, covered in ((a, {0, 1, 2}), (b, {0, 1})):
                if mask not in covered and mask ^ shift not in covered:
                    use = mask
                    break
            misses += int(use in order or use ^ shift in order)
        assert F(misses, size**3) == expected
    print("Direct retry enumeration:", 3 * size**3, "choices")


def supplied_family():
    # Rz occupies the low four bits. At most one reservation in each coset.
    # All attempts coincide. The active order of each reservation may differ.
    translates = averages = 0
    worst = F(0)
    for keys in product((None, 0, 1, 2, 3), repeat=4):
        reserved = {16 * i + x for i, x in enumerate(keys) if x is not None}
        bad = [set() for _ in range(3)]
        for y in range(64):
            hit = {z for z in range(16) if z ^ y in reserved}
            assert len(hit) <= 1
            translates += 1
            for z in range(16):
                for endpoint in (z, z ^ y):
                    if endpoint in reserved:
                        bad[endpoint % 3].add((y, z))
        union = set.union(*bad)
        cover = prefixes(bad)

        def rows(pairs):
            result = [0] * 64
            for y, z in pairs:
                result[y] |= 1 << z
            return result

        assert all(row.bit_count() <= 2 for row in rows(union))
        rejected = [rows(c) for c in cover]
        for order in bad:
            failed = rows(order)
            for budget in (1, 2, 3, 7):
                stages = [rejected[min(3, budget >> j)] for j in range(budget.bit_length())]
                total = 0
                for y, row in enumerate(failed):
                    # Count all candidate sequences by their first accepted index.
                    reach = 1
                    for j, stage in enumerate(stages):
                        remaining = len(stages) - j
                        total += reach * (row & ~stage[y]).bit_count() * 16**remaining
                        reach *= stage[y].bit_count()
                    total += reach * row.bit_count()
                miss = F(total, 64 * 16**(len(stages) + 1))
                assert miss <= F(1, 6 * budget) + F(1, 8 * budget)
                worst = max(worst, miss)
                averages += 1
    print("Supplied family:", translates, "translates,", averages, "means, largest miss", worst)


def small_encoder():
    # Two blocks of two rows, one changed order, a single reserved table.
    special = 0b10110100
    marker = 0b01010101
    identity = (0, 1, 2, 3)
    orders = [(1, 0, 2, 3), (0, 1, 3, 2)]

    def encode(records):
        table = 0
        for i, mask in records:
            table |= mask << (2 * i)
        tags = tuple(i for i, _ in records)
        if table == special and tags in orders:
            return table, 256 + orders.index(tags)
        return table, table

    def version(table, tags):
        return encode([(i, (table >> (2 * i)) & 3) for i in tags])[1]

    decoded = {}
    records = list(product(range(4), repeat=2))
    for raw in product(records, repeat=4):
        effect, code = encode(raw)
        assert decoded.setdefault(code, effect) == effect
    assert len(decoded) == 258 and set(decoded.values()) == set(range(256))
    print("Exact encoder:", len(records)**4, "lists,", len(decoded), "messages")

    tests = failures = 0
    for changed in (False, True):
        versions = orders if changed else [identity, identity]
        for mask, shift in product(range(256), repeat=2):
            ends = (mask, mask ^ shift)
            triples = {tuple(version(t, order) for t in (marker, *ends))
                       for order in versions}
            assert (len(triples) == 1) == (not changed or special not in ends)
            failures += int(len(triples) == 2)
            tests += 1
    print("Triple comparisons:", tests, "attempts,", failures, "misses")


def posterior():
    p = F(1, 8)
    tests = 0
    for q in range(5):
        theta = F(1, 2 * (q + 1))
        joint = {}
        for bits in product(range(2), repeat=q + 3):
            a, b, *triggers = bits
            mass = prod(u if bit else 1 - u
                        for bit, u in zip(bits, [p, p] + [theta] * (q + 1)))
            history = tuple(a or (b and c) for c in triggers[:-1])
            new = a or (b and triggers[-1])
            joint.setdefault(history, [F(0), F(0)])[new] += mass
        assert sum(map(sum, joint.values())) == 1
        for history, masses in joint.items():
            conditional = masses[1] / sum(masses)
            assert conditional >= (theta if any(history) else p * theta / 4)
            tests += 1
    print("Hidden trigger:", tests, "posterior distributions")


def ratio():
    # Restrict a full injection to a prefix and count its completions.
    labels = range(7)
    tests = 0
    for d in range(5):
        counts = {}
        for assignment in permutations(labels, 4):
            observed = assignment[:d]
            counts[observed] = counts.get(observed, 0) + 1
        total = sum(counts.values())
        expected = prod(F(7, 7 - i) for i in range(d))
        for observed in product(labels, repeat=d):
            likelihood = F(counts.get(observed, 0) * 7**d, total)
            assert likelihood == (expected if len(set(observed)) == d else 0)
            tests += 1
    print("Label restriction:", tests, "likelihood ratios")


def mixed():
    # Exhaust all allocations of <= Q observations among D distinct tables.
    # Check the posterior mixture in both cases (zero and positive transcripts).
    p = F(1, 8)
    allocations = histories = 0
    for d, budget in product(range(1, 6), range(7)):
        theta = F(d, 2 * (budget + d))
        lower = []
        for r in range(budget + 1):
            u = p * theta * (1 - theta)**r / 2
            lower.append(u)
            for history in product(range(2), repeat=r):
                # For each hidden (a,b), likelihood of the observed answers.
                posterior = {}
                for a, b in product(range(2), repeat=2):
                    prior = (p if a else 1 - p) * (p if b else 1 - p)
                    rate = 1 if a else theta if b else 0
                    likelihood = prod(rate if v else 1 - rate for v in history)
                    for new in range(2):
                        posterior[a, b, new] = prior * likelihood * (rate if new else 1 - rate)
                mass = sum(posterior.values())
                active = sum(v for (_, _, new), v in posterior.items() if new)
                assert active >= u * mass > 0
                residual = []
                for (_, _, new), v in posterior.items():
                    forced = v / active if new else F(0)
                    residual.append((v / mass - u * forced) / (1 - u))
                assert min(residual) >= 0 and sum(residual) == 1
                histories += 1
        for counts in product(range(budget + 1), repeat=d):
            if sum(counts) <= budget:
                assert prod(lower[r] for r in counts) >= (p*d / (16*(budget + d)))**d
                allocations += 1
    print("Mixed calls:", histories, "posterior mixtures,", allocations, "allocations")


def degree(values):
    """Subset inversion on a Boolean cube in bit-mask order."""
    coef = list(values)
    step = 1
    while step < len(coef):
        for i in range(len(coef)):
            if i & step:
                coef[i] = (coef[i] - coef[i ^ step]) % 3
        step *= 2
    return max((i.bit_count() for i, c in enumerate(coef) if c), default=-1)


def algebra():
    # Coordinates are independent failure bits. Probabilities are 1/4, 1/2, 3/4.
    masses = [prod(u if i >> j & 1 else 4 - u for j, u in enumerate((1, 2, 3)))
              for i in range(8)]
    assert sum(masses) == 64
    support = weighted = 0
    for values in product(range(3), repeat=8):
        d = degree(values)
        if d >= 0:
            nonzero = sum(m for m, v in zip(masses, values) if v)
            assert nonzero * 4**d >= 64
            support += 1
        if values[-1] == 0:
            indicator = [(1 - v * v) % 3 for v in values]
            assert degree(indicator) <= 2 * max(0, d)
            assert sum(m * v for m, v in zip(masses, indicator)) * 4**max(0, 2*d) >= 64
            weighted += 1
    print("Biased cube:", support, "nonzero functions,", weighted, "zero at all failures")

    # Each leaf selects both the sign and the endpoint pair after one probe.
    terms = []
    for probe in range(3):
        for left, right in product(product(range(3), repeat=2), repeat=2):
            values = []
            for flags in range(8):
                pair, weight = right if flags >> probe & 1 else left
                values.append(weight * (1 - (flags >> pair & 1)))
            assert degree(values) <= 2 and not values[-1]
            terms.append(values)
    for x, y in product(terms, repeat=2):
        result = [(a + b) % 3 for a, b in zip(x, y)]
        assert degree(result) <= 2 and not result[-1]
    print("Adaptive weights:", len(terms), "trees,", len(terms)**2, "sums")

    # Over F_3 two groups never cancel. Three unit contributions can.
    tests = 0
    for d in range(1, 6):
        result = []
        for flags in range(1 << (2*d)):
            group = (1 << d) - 1
            first = (flags & group) != group
            second = (flags >> d) != group
            value = (first + second) % 3
            assert bool(value) == (flags != (1 << (2*d)) - 1)
            result.append(value)
            tests += 1
        assert degree(result) == d
        assert degree([(1 - x*x) % 3 for x in result]) == 2*d
    assert (1 + 1 + 1) % 3 == 0
    print("Two groups:", tests, "inputs, degrees d and 2d for d = 1 through 5")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    greedy()
    supplied_family()
    small_encoder()
    posterior()
    ratio()
    mixed()
    algebra()

