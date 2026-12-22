"""Finite checks for 'How closely can a circuit undo the order?'

Run python3 -B repair.py with assertions enabled, Python 3.10 or later.
Small models use reduced lengths and thresholds, as described in the text.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb
from random import Random


def effect(records, w):
    result = 0
    for j, mask in records:
        result |= mask << (w * j)
    return result


def lookup():
    # Five two-row blocks suffice for two possible codes per table. Two-bit masks.
    blocks = 5
    words = list(product(range(2), repeat=2))
    examined = nonzero = 0
    for fixed, tags, proposed in product(words, repeat=3):
        reference = [(1 + b % 3, 1 + (b + 1) % 3) for b in range(blocks)]
        second = [tuple(x ^ u for x, u in zip(row, fixed)) for row in reference]

        def encode(tables, ix, masks):
            records = [(2 * b + j, row[j]) for b, row in enumerate(tables)
                       for j in range(2)]
            records[2 * ix:2 * ix + 2] = [(2 * ix + j, z) for j, z in zip(tags, masks)]
            flag = sum((i + 1) * (j ^ z) for i, (j, z) in enumerate(records)) & 1
            return effect(records, 2), flag

        versions = []
        for b in range(blocks):
            pairs = []
            for z in product(range(4), repeat=2):
                v = tuple(a ^ p for a, p in zip(z, proposed))
                pairs.append((encode(reference, b, z), encode(second, b, v)))
            versions.append(pairs)
        counts = []
        for a, b in combinations(versions, 2):
            counts.append(sum(x == y for x in a for y in b))
            examined += len(a) * len(b)
        assert max(counts) <= 1
        bit = 1
        for c in counts:
            bit = bit * (1 - c) % 3
        bit = (1 - bit) % 3
        good = len(set(tags)) == 2 and proposed == tuple(fixed[i] for i in tags)
        assert bit == good
        nonzero += bit
    print("Fixed words:", examined, "guess pairs, 64 inputs,", nonzero, "accepted")


def spread(x):
    return sum(3 << (2 * j) for j in range(4) if x >> j & 1)


def check_mixing():
    # Length-two repetition on four one-bit words. Count the joint fibres
    # of W(X), W(Y) for one difference of each possible row weight.
    tests = 0
    probabilities = []
    for d in range(5):
        x = 5
        y = x ^ ((1 << d) - 1)
        counts = Counter((r ^ (z & spread(x)), r ^ (z & spread(y)))
                         for r in range(256) for z in range(256))
        assert len(counts) == 256 * 4**d
        assert set(counts.values()) == {256 // 4**d}
        hits = sum(c for (a, b), c in counts.items() if (a ^ b).bit_count() <= 1)
        assert hits * 4**d == (1 + 2 * d) * 65536
        probabilities.append(str(1 + 2 * d) + "/" + str(4**d))
        tests += sum(counts.values())
    print("Conditional mixing:", tests, "pairs, ball probabilities", *probabilities)


def mean_bound():
    # Exhaust all relations on a binary two-coordinate table, including
    # relations that accept every proposal at just one fixed input.
    trials = tight = 0
    for changes in (1, 2, 3):
        atoms = Counter((r, r ^ (z & changes)) for r in range(4) for z in range(4))
        for test in range(1 << 16):
            hits = sum(count for (x, y), count in atoms.items() if test >> (4*x+y) & 1)
            # P[hit] <= mean list size times the largest conditional atom.
            rhs = 4 * test.bit_count()
            lhs = hits * (1 << changes.bit_count())
            assert lhs <= rhs
            tight += lhs == rhs
            trials += 1
    print("Mean bound:", trials, "relations and changes,", tight, "equalities")


def trial(x, y, r, z):
    a = r ^ (z & spread(x))
    b = r ^ (z & spread(y))
    # Individual trials may miss true inputs or accept false ones.
    return a != 0 and (a ^ b).bit_count() <= 1


def fix_trials():
    rng = Random(4217)
    for _ in range(2000):
        choices = [(0, 0b01010101)] + [(rng.randrange(256), rng.randrange(256))
                                         for _ in range(8)]
        answers = {(x, y): sum(trial(x, y, *c) for c in choices) > 4
                   for x in range(16) for y in range(16)}
        if not all(answers[x, x] for x in range(16)):
            continue
        if any(answers[x, y] for x, y in answers if (x ^ y).bit_count() > 1):
            continue
        near = sum(answers[x, y] for x, y in answers if (x ^ y).bit_count() == 1)
        misses = sum(not trial(x, x, *c) for c in choices for x in range(16))
        distant = sum(trial(x, y, *c) for c in choices for x, y in answers
                      if (x ^ y).bit_count() > 1)
        if near and misses and distant:
            print("Nine fixed trials: misses", misses, "and distant hits", distant,
                  "before majority,", near, "near hits after majority")
            return answers
    raise AssertionError("No suitable finite family")


def pad(rows):
    assert len(rows) <= 2
    return rows + [(0, k, 0) for k in range(2 - len(rows))]


def joint(left, right):
    return sum(all(left[i][b] == right[perm[i]][b]
                   for i in range(2) for b in range(3)) for perm in ((0, 1), (1, 0)))


def sparse_and_full():
    votes = fix_trials()
    subsets = [s for k in range(3) for s in combinations(range(4), k)]
    # For each possible gathered record list count the compatible guesses
    # of a reference subset and a common matching permutation.
    counts = Counter()
    keys = [tuple(pad(list(rows))) for n in range(3)
            for rows in product([(1, j, b) for j in range(4) for b in range(2)], repeat=n)
            if len({r[1] for r in rows}) == n]
    for y in range(16):
        for chosen in subsets:
            right = pad([(1, j, (y >> j) & 1) for j in chosen])
            for left in keys:
                counts[y, left] += joint(left, right)
    assert max(counts.values()) == 1
    total = valid = accepts = fixed = 0
    for pi in product(range(4), repeat=4):
        for raw in range(16):
            for y in range(16):
                total += 1
                oracle = sorted(pi) == list(range(4)) and all(
                    (raw >> i) & 1 == (y >> j) & 1 for i, j in enumerate(pi))
                result = 0
                if len(set(pi)) == 4:
                    valid += 1
                    x = sum(((raw >> i) & 1) << j for i, j in enumerate(pi))
                    d = (x ^ y).bit_count()
                    terms = [0] * 3
                    for chosen in subsets:
                        # One possible unequal word for a binary incoming payload.
                        left = pad([(1, pi[i], 1 - ((raw >> i) & 1)) for i in chosen])
                        terms[len(chosen)] += counts[y, tuple(left)]
                    assert terms == [comb(d, i) for i in range(3)]
                    for cap in (1, 2):
                        sparse = sum((-1)**i * terms[i] for i in range(cap + 1)) % 3
                        if d <= cap:
                            assert sparse == int(d == 0)
                    result = int(votes[x, y]) * ((terms[0] - terms[1]) % 3)
                    fixed += votes[x, y] and not result
                assert result == int(oracle)
                accepts += result
    print("Combined check:", total, "inputs,", valid, "with valid tags,", accepts,
          "accepted,", fixed, "false matches removed")
    left = [(1, 0, 1), (1, 1, 0)]
    right = [(1, 0, 0), (1, 1, 1)]
    assert joint(left, right) == 0
    assert all(sorted(x[b] for x in left) == sorted(x[b] for x in right) for b in range(3))
    print("Control: separate chunk permutations accept a mismatched pair")


def subset_masks(a, length):
    singles = [1 << j for j in range(1 << a)]
    assert len(singles) <= length < 1 << (1 << a)
    answer = list(singles)
    x = 1
    while len(answer) < length:
        if x.bit_count() > 1:
            answer.append(x)
        x += 1
    return answer


def variation(j, subsets, a):
    # Evaluate by one OR per nonsingleton and compare to direct membership.
    bits = {}
    for mask in subsets:
        hi = 1 << (mask.bit_length() - 1)
        if mask == hi:
            bits[mask] = (1 << j) == mask
        else:
            bits[mask] = bits[hi] or bits[mask ^ hi]
    result = sum(int(bits[s]) << i for i, s in enumerate(subsets))
    assert result == sum(((s >> j) & 1) << i for i, s in enumerate(subsets))
    return (result << (a + 1)) | (1 << a) | j


def correct(records, a, enable, blocks, variations):
    # No ordered table is used to calculate the correction.
    p = 0
    for j, mask in records:
        if j == 0:
            p |= mask & ((1 << a) - 1)
    step = len(records) // blocks
    v = sum((records[i * step][0] & 1) << i for i in range(a + enable))
    if p or (v >> a) != (1 << enable) - 1:
        return 0
    return variations[v & ((1 << a) - 1)]


def base(table, a):
    return ((table >> a) << (a + 1)) | (table & ((1 << a) - 1))


def decode(code, a, variations):
    if (code >> a) & 1:
        code ^= variations[code & ((1 << a) - 1)]
    return ((code >> (a + 1)) << a) | (code & ((1 << a) - 1))


def full_lists():
    # Shortened enable condition for w=2. All six tail positions are distinct.
    a = 2
    masks = subset_masks(a, 6)
    variations = [variation(j, masks, a) for j in range(4)]
    used = {}
    corrected = 0
    for records in product(tuple(product(range(4), repeat=2)), repeat=4):
        t = effect(records, 2)
        u = correct(records, a, 1, 4, variations)
        code = base(t, a) ^ u
        assert decode(code, a, variations) == t
        assert used.setdefault(code, t) == t
        corrected += u != 0
    print("Four-row lists: 65536 decoded,", len(used), "codes reached,",
          corrected, "nonzero corrections")


def anf(values):
    out = list(values)
    step = 1
    while step < len(out):
        for i in range(len(out)):
            if i & step:
                out[i] ^= out[i ^ step]
        step *= 2
    return out


def rank(values):
    pivots = {}
    for x in values:
        while x:
            i = x.bit_length() - 1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def check_profiles():
    # Original parameters at w=4, a=3, 8 blocks of 2 addresses.
    a = 3
    masks = subset_masks(a, 61)
    variations = [variation(j, masks, a) for j in range(8)]
    all_changes = []
    sizes = []
    for p in range(8):
        changes = []
        for v in range(256):
            pi = [i ^ ((v >> (i // 2)) & 1) for i in range(16)]
            records = [(j, p if j == 0 else 0) for j in pi]
            u = correct(records, a, 4, 8, variations)
            assert decode(base(p, a) ^ u, a, variations) == p
            changes.append(u)
        sizes.append(len(set(changes)))
        all_changes.extend(changes)
    assert sizes == [9] + [1] * 7
    assert sum(sizes) == 16
    profiles = {tuple((u >> i) & 1 for u in all_changes[:256]) for i in range(4, 65)}
    assert len(profiles) == 61
    mixed = anf(all_changes)
    terms = [i for i, u in enumerate(mixed) if u]
    assert min((i & 255).bit_count() for i in terms) == 4
    assert max((i >> 8).bit_count() for i in terms) == 3
    assert rank(mixed[:256]) == 8
    print("Eight switches: 61 tail profiles, rank 8, mixed table degree 3, mean 2")


def check_span():
    # Graphs of all maps from 3 pivot coordinates to 4 remaining coordinates.
    checks = 0
    for rows in product(range(8), repeat=4):
        for x in range(8):
            direct = sum(((x & r).bit_count() & 1) << j for j, r in enumerate(rows))
            groups = []
            for group in (3, 4):
                parities = {0: 0}
                for s in range(1, 8):
                    if s & ~group == 0:
                        parities[s] = parities[s & (s - 1)] ^ bool(x & (s & -s))
                groups.append(parities)
            fast = sum((groups[0][r & 3] ^ groups[1][r & 4]) << j
                       for j, r in enumerate(rows))
            assert fast == direct
            checks += 1
    print("Grouped parity membership:", checks, "predicted suffixes")


if __name__ == "__main__":
    assert __debug__
    lookup()
    check_mixing()
    mean_bound()
    sparse_and_full()
    full_lists()
    check_profiles()
    check_span()

