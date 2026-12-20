"""Finite checks for 'What does it cost to recover a distinction?'

Run with python3 -B recover.py on Python 3.10 or later. These toy sizes
exercise local identities. They are outside the asymptotic parameter range.
"""
from collections import Counter
from itertools import combinations, product
from math import prod
from random import Random


def effect(records, n):
    state = [0]*n
    for j, mask in records:
        state[j] |= mask
    return tuple(state)


def weighted_sum(words, w):
    return sum(k for word in words for k in range(1, w+1)
               if word & (1 << (k-1)))


def code_test():
    # w=2, p=3, one reserved cell in column one of row zero.
    messages = {}
    seen = wrong = 0
    for records in product(tuple(product(range(4), repeat=2)), repeat=4):
        t = effect(records, 4)
        flag = weighted_sum(t, 2) % 3 == 0
        raw_flag = weighted_sum((word for _, word in records), 2) % 3 == 0
        if len({a for a, _ in records}) == 4:
            assert raw_flag == flag
        wrong += raw_flag != flag
        body = list(t)
        if flag:
            body[0] = (body[0] & 2) | (records[0][0] & 1)
        message = flag, tuple(body)
        assert messages.setdefault(message, t) == t
        if flag:
            body[0] &= 2
            missing = -weighted_sum(body, 2) % 3
            assert missing in (0, 1)
            body[0] |= missing
        assert tuple(body) == t
        seen += 1
    assert seen == 65536 and len(messages) == 342 and wrong == 18480
    print(f"Code: {seen} lists, {len(messages)}/512 names,"
          f" {wrong} failures of the raw sum with repetitions")


def paired_writes(cells, w, p, count):
    """Choose one cell per unequal-column pair, fixing the other writes."""
    pool = sorted(cells)
    assert len(pool) >= (1 << w) + 2*p
    assert p <= count <= len(pool)-p
    pairs = []
    for _ in range(p-1):
        x = pool.pop(0)
        y = next(z for z in pool if z % w != x % w)
        pool.remove(y)
        pairs.append((x, y))
    fixed = set(pool[:count-len(pairs)])
    residues = {}
    for chosen in product(*pairs):
        written = fixed | set(chosen)
        assert len(written) == count and written <= cells
        residues[sum(1 + i % w for i in written) % p] = written
    assert set(residues) == set(range(p))
    return residues


def modular_tests():
    cases = 0
    for columns in product(range(9), repeat=3):
        cells = {3*j+k for k, height in enumerate(columns) for j in range(height)}
        if len(cells) >= 18:
            for t in range(5, len(cells)-4):
                paired_writes(cells, 3, 5, t)
                cases += 1
    # The low two bits contribute an integer in [0,3]. An extra cell
    # of weight 5-4 makes residue four available as well.
    for rest in range(5):
        need = (1-rest) % 5
        choices = [(extra, bits) for extra, bits in product(range(2), range(4))
                   if extra == (need >= 4) and (bits+extra+rest) % 5 == 1]
        assert len(choices) == 1

    # w=4 gives room on both sides of the same middle table.
    middle = set(range(1, 32))
    zeros = set(range(64)) - middle

    def residue(t):
        return sum(1 + cell % 4 for cell in t) % 5

    before = middle - paired_writes(middle, 4, 5, 5)[residue(middle)]
    after = middle | paired_writes(zeros, 4, 5, 5)[-residue(middle) % 5]
    assert before < middle < after
    assert [residue(t) == 0 for t in (before, middle, after)] == [True, False, True]
    # The first addresses of natural order and the first transposition.
    colors = [tuple(a if residue(t) == 0 else None for a in (0, 1))
              for t in (before, middle, after)]
    assert [u == v for u, v in colors] == [False, True, False]
    print(f"Modular rule: {cases} column-count layers, 5 completion residues,"
          " one pair separated, merged and separated again")


def top_term():
    # Bit z of a truth table is its value at the four-bit word z.
    def sums(f, support):
        return [(f & mask).bit_count() % 2 for mask in fibers[support]]

    fibers = {}
    for subset in range(16):
        by_free = Counter()
        for z in range(16):
            by_free[z & ~subset] |= 1 << z
        fibers[subset] = list(by_free.values())
    monomials = sorted(range(16), key=int.bit_count, reverse=True)
    by_degree = Counter()
    evaluation = [sum(1 << x for x in range(16) if x & s == s)
                  for s in range(16)]
    # Visit every nonzero polynomial in Gray code order. Update its
    # evaluations from the one monomial that was added or removed.
    f = previous = 0
    for i in range(1, 1 << 16):
        coefficients = i ^ (i >> 1)
        f ^= evaluation[(coefficients ^ previous).bit_length() - 1]
        previous = coefficients
        top = next(s for s in monomials if coefficients >> s & 1)
        assert f and all(sums(f, top))
        by_degree[top.bit_count()] += 1
    assert sum(by_degree.values()) == 65535
    bad = sum(1 << x for x in range(16)
              if ((x & 3) == 3) ^ bool(x & 4))
    assert all(sums(bad, 3)) and not any(sums(bad, 5))
    print(f"Top monomial: {sum(by_degree.values())} nonzero four-bit functions,"
          " wrong support cancels")


def valid(js, xs, ys):
    return sorted(zip(js, xs)) == list(enumerate(ys))


def static(js, table):
    """Fixed lookup by the two-mask test, run separately for each bit.

    Each candidate field must pass. A field accepted at the right address
    has exactly one successful mask guess. The table here has two rows.
    """
    received = [0, 0]
    for k in range(max(table).bit_length()+1):
        field = [(word >> k) & 1 for word in table]
        r = (1, 3)
        s = tuple(a ^ b for a, b in zip(r, field))
        passing = []
        for candidate in product(range(2), repeat=2):
            successes = 0
            for z in product(range(4), repeat=2):
                other = tuple(u ^ v for u, v in zip(z, candidate))
                successes += (effect(zip(js, z), 2) == r and
                              effect(zip(js, other), 2) == s)
            assert successes == int(valid(js, candidate, field))
            if successes:
                passing.append(candidate)
        if not passing:
            assert js[0] == js[1]
            return None
        assert len(passing) == 1
        for i in range(2):
            received[i] |= passing[0][i] << k
    assert received == [table[j] for j in js]
    return received


def comparison_checks():
    # Three blocks of four rows. Each group has two physical rows of
    # two bits. The chosen input to its single output port can vary.
    rng = Random(2317)
    addresses = rng.sample(range(12), 12)
    slots = [addresses[4*b:4*b+4] for b in range(3)]
    layouts = []
    selected = set()
    for b in range(3):
        data = []
        for j in range(2):
            r, s = slots[b][2*j:2*j+2]
            port = (b+2*j) % 4
            selected.add(2*(r, s)[port//2] + port % 2)
            data.append((r << 6) | (s << 2) | port)
        layouts.append(data)
    spare = sorted(set(range(24))-selected)[:2]
    descriptors = {(js, b): static(js, layouts[b])
                   for js, b in product(product(range(2), repeat=2), range(3))}

    def table(ys, u, v):
        words = [0]*12
        for layout in layouts:
            for j, entry in enumerate(layout):
                addr = (entry >> 6, (entry >> 2) & 15)
                port = entry & 3
                words[addr[port//2]] |= ys[j] << (port % 2)
        for pos, bit in zip(spare, (u, v)):
            words[pos//2] |= bit << (pos % 2)
        return tuple(words)

    def candidates(t, b, js, xs):
        desc = descriptors[js, b]
        counts = Counter()
        if desc is None:
            return counts
        order = list(range(12))
        for i, info in enumerate(desc):
            order[slots[b][2*i]] = info >> 6
            order[slots[b][2*i+1]] = (info >> 2) & 15
        assert sorted(order) == list(range(12))
        for masks in product(range(4), repeat=4):
            if any(((masks[2*i+(info & 3)//2] >> (info & 1)) & 1) != xs[i]
                   for i, info in enumerate(desc)):
                continue
            words = list(t)
            for loc, mask in zip(slots[b], masks):
                words[loc] = mask
            result = effect(zip(order, words), 12)
            # Model an exact code by a table and an order class.
            # On the three flagged completions at most two colors occur.
            high = all((result[z//2] >> (z % 2)) & 1 for z in spare)
            moved = [i for i in range(3) if any(order[z] != z for z in slots[i])]
            color = (1 + moved[0]) if moved else 0
            counts[result, color if high else color % 2] += 1
        return counts

    trials = true = missed = 0
    for js, xs, ys in product(product(range(2), repeat=2), repeat=3):
        answer = even = 0
        for u, v in product(range(2), repeat=2):
            t = table(ys, u, v)
            versions = [candidates(t, b, js, xs) for b in range(3)]
            bits = []
            for first, second in combinations(versions, 2):
                c = sum(n*second[key] for key, n in first.items())
                assert c in (0, 1)
                bits.append(c)
            result = (1 - prod(1-c for c in bits)) % 2
            assert not result or valid(js, xs, ys)
            if not (u and v):
                assert result == valid(js, xs, ys)
                answer ^= result
            if u == 0:
                even ^= result
        assert answer == valid(js, xs, ys) and even == 0
        missed += answer != even
        true += answer
        trials += 1
    assert (trials, true, missed) == (64, 8, 8)
    print(f"Tagged transfer: {trials} inputs, {true} true,"
          f" even completion count loses {missed}")


def streaming():
    # The nondeterministic run guesses a single occurrence of one.
    # Position eight splits each sixteen-bit input into two pieces.
    all_words = set(range(256))
    nonzero = all_words - {0}
    products = [(all_words, nonzero), (nonzero, all_words)]
    counts = Counter(t for sides in products for t in product(*sides))
    assert set(counts) == set(product(all_words, repeat=2)) - {(0, 0)}
    assert counts[1, 1] == 2  # both boundary states can work
    for sides in products:
        fixed = [sorted(side)[:2] for side in sides]
        differing = [(x ^ y) & -(x ^ y) for x, y in fixed]
        completions = Counter((int(bool(x & differing[0])),
                               int(bool(y & differing[1])))
                              for x, y in product(*fixed))
        assert completions == Counter(product(range(2), repeat=2))
    print(f"One pass: {len(counts)} accepted,"
          f" {sum(v == 2 for v in counts.values())} in both products")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    code_test()
    modular_tests()
    top_term()
    comparison_checks()
    streaming()
