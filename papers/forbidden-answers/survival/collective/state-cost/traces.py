"""Checks for 'What survives averaging over orders?'

Run python3 -B traces.py with assertions enabled. Uses Python 3.10+.
All examples are finite checks. No asymptotic lower bound is inferred.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod
from random import Random


def eliminate(rows):
    """Return rank, and determinant for a square matrix, over F_3."""
    a = [list(row) for row in rows]
    n, m = len(a), len(a[0])
    r, det = 0, 1
    for j in range(m):
        p = next((i for i in range(r, n) if a[i][j] % 3), None)
        if p is None:
            continue
        if p != r:
            a[r], a[p] = a[p], a[r]
            det = -det
        pivot = a[r][j] % 3
        det *= pivot
        for i in range(r+1, n):
            factor = a[i][j] * pivot % 3  # Every nonzero element is self-inverse.
            a[i] = [(x-factor*y) % 3 for x, y in zip(a[i], a[r])]
        r += 1
    return r, det % 3 if n == m == r else 0


def signed_orders(k):
    for order in permutations(range(k)):
        inv = sum(x > y for x, y in combinations(order, 2))
        yield order, (-1)**inv


def pairing(rows):
    return [[sum(x*y*y for x, y in zip(left, right)) % 3 for right in rows]
            for left in rows]


def expand(matrix, orders, signed=True, omit_identity=False):
    return sum((sign if signed else 1) * prod(matrix[i][j] for i, j in enumerate(p))
               for p, sign in orders
               if not omit_identity or p != tuple(range(len(p)))) % 3


def check_counts():
    choices = [x for x in product(range(3), repeat=4) if sum(x) % 3 == 1]
    profiles = [tuple(2*pair.count(i) % 3 for i in range(4))
                for pair in combinations_with_replacement(range(4), 2)]
    cases = invertible = 0
    for k, options in ((3, choices), (4, profiles)):
        orders = list(signed_orders(k))
        for rows in product(options, repeat=k):
            m = pairing(rows)
            assert all(m[i][i] == 1 for i in range(k))
            d = expand(m, orders)
            assert d == eliminate(m)[1]
            if d:
                assert eliminate(rows)[0] == k
                invertible += 1
            cases += 1
    # Four seeds with different exceptional messages.
    first, second = (3, 0, 1), (0, 3, 1)
    assert first != second and pairing([first, second]) == [[1, 1], [1, 1]]
    orders = list(signed_orders(2))
    assert expand(pairing([first, second]), orders) == 0
    assert expand(pairing([first, second]), orders, signed=False) == 2
    # Ordinary dot products would not have the required diagonal.
    assert sum(x*x for x in (1, 1, 2)) % 3 == 0
    print(f"Counts: {cases} arrays, {invertible} invertible pairings,"
          " unsigned control 2 instead of 0")


def group_guess(tag):
    # Two groups in one bin and three disjoint suffixes per color in each group.
    return (0,) + tuple(range(3*tag, 3*tag+3))*2


def change(guess, k):
    return tuple(value ^ int(i == k) for i, value in enumerate(guess))


def effects(y, tags, payloads, guesses, linked=True):
    """Use a sparse OR table. All inactive rows can be taken to be zero."""
    parts = []
    for color, incoming in product(range(2), repeat=2):
        table = {}
        for i in range(2):
            j = tags[i] if incoming else i
            h, *suffixes = guesses[i] if incoming else group_guess(j)
            local = suffixes[3*color:3*color+3]
            description = suffixes if linked else local
            data = sum(u << (3*q) for q, u in enumerate(description))
            masks = [(4 << 18) | (j << 3) | local[1], (5 << 18) | data,
                     (6 << 18) | (payloads[i] if incoming else y[j])]
            for u, mask in zip(local, masks):
                address = h, color, u
                table[address] = table.get(address, 0) | mask
        parts.append(tuple(sorted(table.items())))
    # The colors have disjoint addresses.
    return [(parts[i], parts[2+j]) for i, j in product(range(2), repeat=2)]


def check_links():
    cases = true = comparisons = 0
    orders = list(signed_orders(4))
    words = list(product(range(2), repeat=2))
    for y, tags, payloads in product(words, repeat=3):
        ok = tags[0] != tags[1] and tuple(y[j] for j in tags) == payloads
        true += ok
        genuine = tuple(map(group_guess, tags))
        # Change the high part or one suffix of either or both positions.
        options = [[change(g, k) for k in range(-1, 7)] for g in genuine]
        total = 1  # The identity permutation is counted only once.
        for guesses in product(*options):
            values = effects(y, tags, payloads, guesses)
            equal = [[int(x == z) for z in values] for x in values]
            for i, j in combinations(range(4), 2):
                assert equal[i][j] == (ok and guesses == genuine)
                comparisons += 1
            total += expand(equal, orders, omit_identity=True)
            cases += 1
        assert (1-total) % 3 == int(ok)

    # Sum over the genuine guess and one extra option for color one.
    y = tags = (0, 1)
    genuine = tuple(map(group_guess, tags))
    bad = change(genuine[0], 4), genuine[1]
    result = []
    for linked in (True, False):
        total = 1
        for guess in (genuine, bad):
            values = effects(y, tags, y, guess, linked)
            equal = [[int(x == z) for z in values] for x in values]
            total += expand(equal, orders, omit_identity=True)
        result.append((1-total) % 3)
    assert result == [1, 2]
    print(f"Links: 64 inputs ({true} true), {cases} shared guesses,"
          f" {comparisons} comparisons, linked/unlinked {result}")


def reserve(rules, scans):
    """Reserve last resets, then linearly independent exchanges."""
    slots, addresses = set(scans[0]), set(scans[0])
    fixed, pairs = {}, []
    for rule, scan in zip(rules, scans):
        # Maps are indexed by their two output bits. A constant is a reset.
        for i in reversed(scan):
            if i not in slots:
                continue
            record = next(((a, x) for a, x in product(sorted(addresses), range(2))
                           if rule[i, a, x] in (0, 3)), None)
            if record is not None:
                fixed[i] = record
                slots.remove(i)
                addresses.remove(record[0])
                break
    active = []
    for rule, scan in zip(rules, scans):
        tail = set()
        for i in reversed(scan):
            if i in fixed:
                if rule[(i,)+fixed[i]] in (0, 3):
                    break
            else:
                tail.add(i)
        active.append(tail)

    def term(i, record):
        value = 0
        for j, (rule, tail) in enumerate(zip(rules, active)):
            if i in tail:
                op = rule[(i,)+record]
                assert op in (1, 2)
                value ^= (op & 1) << j
        return value

    span = {0}
    while True:
        candidates = product(combinations(sorted(slots), 2),
                             combinations(sorted(addresses), 2),
                             product(range(2), repeat=2))
        for (i, j), (a, b), (x, y) in candidates:
            left, right = (a, x), (b, y)
            delta = term(i, left) ^ term(i, right) ^ term(j, left) ^ term(j, right)
            if delta not in span:
                span |= {z ^ delta for z in span}
                pairs.append((i, j, left, right))
                slots.difference_update((i, j))
                addresses.difference_update((a, b))
                break
        else:
            assert len(span) == 1 << len(pairs)
            return sorted(slots), sorted(addresses), fixed, pairs


def execute(rules, scans, records):
    result = 0
    for bit, (rule, scan) in enumerate(zip(rules, scans)):
        state = bit % 2
        for i in scan:
            state = (rule[(i,)+records[i]] >> state) & 1
        result |= state << bit
    return result


def check_resets():
    rng = Random(143)
    tables = orders = runs = 0
    shapes = set()
    for trial in range(32):
        n = 7
        scans = [rng.sample(range(n), n) for _ in range(2)]
        rules = []
        for j, scan in enumerate(scans):
            stop = rng.randrange(1, n) if trial % 4 & (1 << j) else 0
            rule = {}
            for t, i in enumerate(scan):
                for a, x in product(range(n), range(2)):
                    rule[i, a, x] = rng.randrange(4) if t < stop else rng.choice((1, 2))
            rules.append(rule)
        slots, addresses, fixed, pairs = reserve(rules, scans)
        shapes.add((len(fixed), len(pairs)))
        for masks in product(range(2), repeat=len(slots)):
            rows = list(zip(addresses, masks))
            reference = None
            for assignment in permutations(rows):
                records = {**fixed, **dict(zip(slots, assignment))}
                values = []
                for orientation in product(range(2), repeat=len(pairs)):
                    for (i, j, x, y), flip in zip(pairs, orientation):
                        records[i], records[j] = (y, x) if flip else (x, y)
                    assert sorted(a for a, _ in records.values()) == list(range(n))
                    values.append(execute(rules, scans, records))
                    runs += 1
                if reference is None:
                    reference = values
                assert Counter(values) == Counter(reference)
                assert values.count(reference[0]) == 1
                orders += 1
            tables += 1
    assert (2, 2) in shapes and (0, 2) in shapes
    print(f"Resets: {len(shapes)} reservation sizes, {tables} completions,"
          f" {orders} orders, {runs} runs")


def check_digits():
    # Count by strictly increasing seed subsets, including sizes 3 and 9.
    subsets = [[sum(1 << i for i in indices) for indices in combinations(range(12), k)]
               for k in (1, 3, 9)]
    for matches in range(1 << 12):
        digits = [sum((mask & matches) == mask for mask in options) % 3
                  for options in subsets]
        assert sum(d * 3**e for e, d in enumerate(digits)) == matches.bit_count()
        for d in (1, 2, 3):
            assert prod(1-x*x for x in digits[:d]) % 3 == int(
                matches.bit_count() % 3**d == 0)
    print("Digits: 4096 seed subsets, exact divisibility by 3, 9 and 27")


def check_majority():
    def score(a, b, c):
        pairs = sum(x == y for left, right in combinations((a, b, c), 2)
                    for x, y in product(left, right))
        triples = sum(x == y == z for x, y, z in product(a, b, c))
        return pairs - 2*triples

    cases = 0
    for flags in product(range(2), repeat=12):
        # The orientations that reach a particular value depend on the version.
        rows = [[(t ^ i, flags[4*i+(t ^ i)]) for t in range(4)]
                for i in range(3)]
        assert score(*rows) == 4
        cases += 1
    # The same message A now hides two values.
    assert score("AB", "AA", "AA") % 3 == 0
    print(f"Majorities: {cases} arrays, merged-value control 0 instead of 2")


def check_ambiguity():
    cases = 0
    for a in range(1, 9):
        copies = 3 if a < 3 else 9
        versions = list(range(a+1)) + [0]*(copies-a-1)
        assert len(set(versions)) > a and copies <= 3*a
        for labels in combinations_with_replacement(range(3), 4):
            rotations = [labels[i % 4:] + labels[:i % 4] for i in versions]
            count = sum(prod(row.count(z) for row in rotations) for z in range(3))
            assert count % 3 == len(labels) % 3
            cases += 1
    # Delete one actual table bit. A mismatch in tag zero's payload disappears
    # in color one but remains visible in color zero.
    def shorten(value):
        return tuple(tuple((key, mask & ~1 if key == (0, 1, 2) else mask)
                           for key, mask in color) for color in value)

    tests = 0
    for y, tags, payloads in product(list(product(range(2), repeat=2)), repeat=3):
        genuine = tuple(map(group_guess, tags))
        ok = tags[0] != tags[1] and tuple(y[j] for j in tags) == payloads
        options = [[change(g, k) for k in range(-1, 7)] for g in genuine]
        for guesses in product(*options):
            shortened = list(map(shorten, effects(y, tags, payloads, guesses)))
            for triple in combinations(shortened, 3):
                assert (len(set(triple)) == 1) == (ok and guesses == genuine)
                tests += 1
    batch = effects((0, 0), (0, 1), (1, 0), (group_guess(0), group_guess(1)))
    assert batch[0] != batch[1] and shorten(batch[0]) == shorten(batch[1])
    assert shorten(batch[0]) != shorten(batch[2])
    print(f"Ambiguity: {cases} padded counts, {tests} triple checks,"
          " two versions miss a false input")


def check_examples():
    signatures = set()
    for perm in permutations(range(8)):
        suffixes = []
        for mark in range(8):
            state = 0
            for i, address in enumerate(perm):
                state ^= address
                if i == mark:
                    state = 0
            suffixes.append(state)
        signatures.add(tuple(suffixes))
    assert len(signatures) == 40320
    def hidden(k, q):
        array = [[i if i == h else k for h in range(q)] for i in range(k)]
        assert all(len(set(column)) <= 2 for column in zip(*array))
        return [[row.count(z)*pow(q, -1, 3) % 3 for z in range(k+1)]
                for row in array]

    for k in (2, 4, 8, 16, 32):
        rows = hidden(k, k if k % 3 == 1 else 2*k)
        assert pairing(rows) == [[int(i == j) for j in range(k)] for i in range(k)]
    raw = hidden(8, 8)
    assert eliminate(raw)[0] == 8 and eliminate(pairing(raw))[0] == 7
    print("Examples: 40320 suffix signatures, at most 2 outputs per fixed value"
          " through K=32, unpadded ranks 8 and 7")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_counts()
    check_links()
    check_digits()
    check_resets()
    check_majority()
    check_ambiguity()
    check_examples()
