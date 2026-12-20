"""Finite checks for 'What must change inside the encoder?'

Run python3 -B wires.py with assertions enabled, Python 3.10 or later.
A vector is an integer. A truth table has one bit per version.
"""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random


def basis(rows):
    pivots = {}
    for value in rows:
        while value:
            i = value.bit_length() - 1
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    return tuple(pivots.values())


def anf(values):
    """Subset transform, also its own inverse, with vector-valued entries."""
    rows = list(values)
    step = 1
    while step < len(rows):
        for i in range(len(rows)):
            if i & step:
                rows[i] ^= rows[i ^ step]
        step *= 2
    return rows


def histogram(records, width):
    """Sort padded batches with one dummy per key. A negative key is invalid."""
    limit = 1 << width
    batch = 4 * limit**2
    totals = [0] * limit
    for i in range(0, len(records), batch):
        current = records[i:i + batch]
        items = [(x, 1) if x >= 0 else (limit, 0) for x in current]
        items += [(limit, 0)] * (batch - len(current))
        items += [(x, 0) for x in range(limit)]
        items.sort()
        marked = []
        last = -1
        for j, (key, inc) in enumerate(items):
            if last != key:
                count = 0
            count += inc
            last = key
            if key < limit and (j + 1 == len(items) or key != items[j + 1][0]):
                marked.append((key, count))
        assert [x for x, _ in marked] == list(range(limit))
        totals = [x + y for x, (_, y) in zip(totals, marked)]
    return totals


def check_histogram():
    rng = Random(1345)
    counts = 0
    for width in range(1, 6):
        u = 1 << width
        batch = 4 * u**2
        for n in (0, 1, batch - 1, batch, batch + 1, batch * 4 * u + 1):
            for bound in (0, 1, u - 1, u):
                raw = [rng.randrange(-1, bound) for _ in range(n)]
                expected = Counter(raw)
                assert histogram(raw, width) == [expected[i] for i in range(u)]
                counts += 1
    print("Batched histograms:", counts, "lists")


def check_schedule():
    # The sites are edges of a cycle, each with its two endpoints as slots.
    # This tests the equations even on long chains of private-slot removals.
    n = 7
    trials = schedules = max_time = 0
    for guess in product(range(5), repeat=n):
        trials += 1
        marks = {i for i in range(n) if guess[i]}
        if not all(guess[i] == 1 + min(guess[i - 1], guess[(i + 1) % n])
                   for i in marks):
            continue
        selected = {}
        for i in marks:
            left, right = i, (i + 1) % n
            slot = min((guess[i - 1], left), (guess[right], right))[1]
            assert slot not in selected
            selected[slot] = i
        # Independently recompute the actual parallel rounds.
        remaining = set(marks)
        times = [0] * n
        iteration = 0
        while remaining:
            iteration += 1
            remove = set()
            for i in remaining:
                private = [s for s in (i, (i + 1) % n)
                           if sum(j in remaining for j in (s, (s - 1) % n)) == 1]
                if private:
                    assert selected[min(private)] == i
                    remove.add(i)
                    times[i] = iteration
            assert remove
            remaining -= remove
        assert tuple(times) == guess
        max_time = max(max_time, iteration)
        schedules += 1
    assert schedules == 2**n - 1 and max_time == 3
    # Without the tie rule, a single marked site has two possible slots.
    print("Private slots:", trials, "time vectors,", schedules,
          "unique schedules, longest", max_time, "rounds, full cycle rejected")


def check_exceptions():
    # Two regions, two ordinary names per region, four possible profiles.
    # Weigh occurrences by use count, not just by the number of sources.
    places = (0, 0, 0, 0, 1, 1, 1)
    weights = (1, 2, 1, 3, 1, 1, 1)
    dictionaries = [set(s) for i in range(3) for s in combinations(range(4), i)]
    tests = total = ties = 0
    for values in product(range(4), repeat=len(places)):
        misses = 0
        for region in (0, 1):
            freq = Counter()
            for row, reg, wgt in zip(values, places, weights):
                if reg == region:
                    freq[row] += wgt
            key = lambda row: (-freq[row], row)
            valid = []
            optimum = []
            best = 100
            for known in dictionaries:
                tests += 1
                if not known <= freq.keys():
                    continue
                exceptional = freq.keys() - known
                cost = sum(freq[x] for x in exceptional)
                if cost < best:
                    best, optimum = cost, [known]
                elif cost == best:
                    optimum.append(known)
                if not exceptional or (len(known) == 2 and
                        min(map(key, exceptional)) > max(map(key, known))):
                    valid.append(known)
            assert len(valid) == 1 and valid[0] in optimum
            ties += len(optimum) > 1
            misses += best
        total += misses <= 1
    print("Regional choices:", tests, "dictionaries,", ties,
          "tied minima resolved,", total, "arrays fit after at most one deletion")



def operation(op, x, y):
    return sum(((op >> (((x >> v) & 1) + 2 * ((y >> v) & 1))) & 1) << v
               for v in range(4))


def check_dictionaries():
    # Two inputs, two copies of the same gate, one two-slot dictionary.
    # Enumerate even the invalid usages of every sorted dictionary.
    guesses = 0
    correct = Counter()
    unsorted = Counter()
    for size in (1, 2):
        for rows in combinations(range(16), size):
            for names in product(range(2), repeat=4):
                guesses += 1
                if set(names) != set(range(size)):
                    continue
                x, y, z, t = names
                records = {(x, y, z), (x, y, t)}
                outs = {x, z, t}
                keys = [tuple((rows[u] >> v) & 1 for u in sorted(outs))
                        for v in range(4)]
                collision = len(set(keys)) < 4
                for op in range(16):
                    if any(operation(op, rows[i], rows[j]) != rows[k]
                           for i, j, k in records):
                        continue
                    key = (rows[x], rows[y], op)
                    correct[key] += int(collision)
                    unsorted[key] += int(collision) * size
    literals = (0, 15, 10, 5, 12, 3)
    accepted = 0
    count = 0
    for x, y, op in product(literals, literals, range(16)):
        z = operation(op, x, y)
        collide = len({((x >> v) & 1, (z >> v) & 1) for v in range(4)}) < 4
        expected = len({x, y, z}) <= 2 and collide
        assert correct[x, y, op] == expected
        count += 1
        accepted += int(expected)
    # Dropping the destination forgets the second, contradictory answer.
    rows = (0, 15)
    records = [(0, 0, 0), (0, 0, 1)]
    ok = [operation(8, rows[x], rows[y]) == rows[z] for x, y, z in records]
    assert ok == [True, False]
    assert unsorted[0, 15, 8] == 2 and correct[0, 15, 8] == 1
    print("Sorted dictionaries:", guesses, "labelled guesses before gate checks,",
          count, "circuits,", accepted, "unique accepts")
    print("Controls: unordered names give 2, dropping the destination hides a conflict")


def predict(f, d, k):
    """Compute equivalence using only the column basis, then check real outputs."""
    q = len(f)
    sample = [v for v in range(q) if v.bit_count() <= d]
    columns = [sum(((f[v] >> b) & 1) << i for i, v in enumerate(sample))
               for b in range(max(f).bit_length())]
    short = basis(columns)
    sparse = [0] * q
    for i, v in enumerate(sample):
        sparse[v] = 1 << i
    coefficients = anf(sparse)
    high = [v for v in range(q) if v.bit_count() > d]
    for v in high:
        coefficients[v] = 0
    weights = anf(coefficients)
    signatures = [tuple((u & wt).bit_count() & 1 for u in short) for wt in weights]
    groups = {}
    for v, sig in enumerate(signatures):
        groups.setdefault(sig, []).append(v)
    # Independent check on full messages, including the unsampled values.
    full = anf(f)
    low = [0 if v.bit_count() > d else x for v, x in enumerate(full)]
    predicted = anf(low)
    assert len(set(zip(signatures, predicted))) == len(set(predicted)) == len(groups)
    rank = len(basis(full[v] for v in high))
    residual = [x ^ y for x, y in zip(f, predicted)]
    assert len(basis(residual)) == rank
    chosen = next((g[:k] for g in groups.values() if len(g) >= k), [])
    hit = bool(chosen) and len({f[v] for v in chosen}) < k
    if len(set(f)) * k**2 <= q and (1 << rank) < k:
        assert hit
    if len(set(f)) == q:
        assert not hit
    return bool(chosen), hit, rank


def check_predictions():
    predicts = hits = 0
    for f in product(range(4), repeat=8):
        for d in (1, 2):
            bucket, hit, _ = predict(f, d, 2)
            predicts += bucket
            hits += hit
    false = 0
    for f in permutations(range(8)):
        bucket, hit, _ = predict(f, 1, 2)
        assert not hit
        false += bucket
    swapped = (0, 1, 2, 4, 3, 5, 6, 7)
    assert predict(swapped, 1, 2)[:2] == (True, False)
    print("Prediction:", 2 * 4**8, "trials,", predicts, "buckets,", hits, "real matches")
    print("Injective control: 40320 permutations,", false, "predicted matches, 0 real")
    # Nontrivial residual, beyond the K=2 experiments. Include the exceptional
    # value at the zero orientation of the eighth note.
    cases = 0
    for point in range(64):
        for d in range(1, 6):
            for first, rest in ((1, 0), (6, 3), (12, 4)):
                f = [first if v == point else rest for v in range(64)]
                assert predict(f, d, 4) == (True, True, 1)
                cases += 1
    print("One exceptional version:", cases, "matches with rank 1 and K=4")


def check_mixed():
    # Normalise F_T(0) = 0. Exhaust every two-bit variation on four
    # versions at four tables allowed by the mean budget of two.
    by_width = {u: [] for u in range(1, 5)}
    for x, y, z in product(range(4), repeat=3):
        by_width[len({0, x, y, z})].append((x, y, z))
    count = 0
    positive = 0
    for widths in product(range(1, 5), repeat=4):
        if sum(widths) > 8:
            continue
        for array in product(*(by_width[u] for u in widths)):
            rows = [anf((0, *r))[1:] for r in array]
            # Transform each switch coefficient in the table variables.
            mixed = [anf(col) for col in zip(*rows)]
            for start in (0, 2):  # j=0 and j=1
                top = max(len(basis(r[start:])) for r in rows)
                for a in (1, 2):
                    rank = len(basis(col[u] for col in mixed[start:] for u in range(4)
                                     if u.bit_count() >= a))
                    lower = top - (2**a - 1)
                    assert rank >= lower
                    positive += lower > 0
            count += 1
    print("Mixed coefficients:", count, "arrays,", 4 * count,
          "rank bounds,", positive, "positive lower bounds")


def pack(a, m):
    """Allocate all base labels, using the kernel of a separate map per hit set."""
    D = 1 << a
    assert m >= D * (a + 1)
    groups = {}
    for table in range(1 << m):
        hit = tuple(j for j in range(D) if ((table >> (a * j)) & (D - 1)) == 0)
        groups.setdefault(hit, []).append(table)
    prefix = 0
    used = set()
    codes = {}
    for hit, tables in sorted(groups.items()):
        k = len(hit)
        if not k:
            continue
        ell = k.bit_length()
        assert len(tables) == (D - 1)**(D - k) * 2**(m - a * D)
        syndromes = [0] * (1 << D)
        for word in range(1 << D):
            for col, j in enumerate(hit, 1):
                if (word >> j) & 1:
                    syndromes[word] ^= col
        kernel = [word for word, s in enumerate(syndromes) if not s]
        assert len(kernel) == 1 << (D - ell)
        assert len(tables) % len(kernel) == 0
        for i in range(0, len(tables), len(kernel)):
            for table, suffix in zip(tables[i:i + len(kernel)], kernel):
                base = (prefix << D) | suffix
                codes[table] = base
                label_set = {base} | {base ^ (1 << j) for j in hit}
                assert used.isdisjoint(label_set)
                used.update(label_set)
            prefix += 1
    assert prefix <= 1 << (m + 1 - D)
    free = sorted(set(range(1 << (m + 1))) - used)
    assert len(free) == len(groups[()])
    codes.update(zip(groups[()], free))
    return codes, prefix


def label(codes, a, d, table, v):
    j = v & ((1 << a) - 1)
    enabled = (v >> a) & ((1 << (d + 1)) - 1) == (1 << (d + 1)) - 1
    hit = (table >> (a * j)) & ((1 << a) - 1) == 0
    return codes[table] ^ ((1 << j) if enabled and hit else 0)


def check_packing(a, m, d, B):
    codes, prefixes = pack(a, m)
    decoder = {}
    coefficients = []
    for table in range(1 << m):
        f = [label(codes, a, d, table, v) for v in range(1 << B)]
        for code in f:
            assert decoder.setdefault(code, table) == table
        coefficients.append(anf(f))
    assert set(decoder) == set(range(1 << (m + 1)))
    rank = len(basis(coefficients[0][v] for v in range(1 << B) if v.bit_count() > d))
    assert rank == 1 << a
    degree = 0
    for v in range(1, 1 << B):
        mixed = anf([r[v] for r in coefficients])
        for u, word in enumerate(mixed):
            if word:
                assert v.bit_count() > d
                degree = max(degree, u.bit_count())
    assert degree == a
    print("Packing:", m, "table bits,", prefixes, "reserved prefixes,",
          len(decoder), "codes, rank", rank, "degree", degree)
    return codes, decoder


def check_lists(codes, decoder):
    # w=2, all four-record lists including missing addresses and repeated writes.
    orders = {}
    for v in range(4):
        order = tuple(i ^ ((v >> (i // 2)) & 1) for i in range(4))
        orders[order] = v
    seen = set()
    count = 0
    for records in product(range(16), repeat=4):
        addresses = tuple(x >> 2 for x in records)
        table = 0
        for x in records:
            table |= (x & 3) << (2 * (x >> 2))
        v = orders.get(addresses, 0)
        code = label(codes, 1, 0, table, v)
        assert decoder[code] == table
        seen.add(code)
        count += 1
    assert seen == set(decoder)
    print("Full addressed domain:", count, "lists,", len(seen), "messages, 0 errors")


if __name__ == "__main__":
    assert __debug__
    check_histogram()
    check_schedule()
    check_exceptions()
    check_dictionaries()
    check_predictions()
    check_mixed()
    check_lists(*check_packing(1, 8, 0, 2))
    check_packing(2, 12, 1, 4)

