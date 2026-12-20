"""Finite checks for What does it cost to forget the order of resets?

Run python3 -B check.py under Python 3.10 or later with assertions enabled.
All word and bit indices in the program start at zero.
"""
from collections import Counter
from itertools import combinations, product
from random import Random

from fixed import check_fixed


def table(records, w):
    result = 0
    for j, x in records:
        result |= x << (j * w)
    return result


def two_values(records, w):
    """Mark the observed value of every bit, with two cells per position."""
    result = 0
    for j, x in records:
        for b in range(w):
            result |= 1 << (2 * (w * j + b) + ((x >> b) & 1))
    return result


def survives(state, query):
    return int(not (state & query))


def physical_cells():
    # In each cell, u,v,z have local indices 0,1,2. Leaves 3,4 encode
    # a write and leaves 5,6 encode a later test. The hub is vertex 14.
    hub = 14
    old = [(hub, i) for i in range(hub)]
    writes, future = [], []
    for i in (0, 7):
        old.extend([(i + a, i + b) for a, b in
                    [(0, 1), (0, 3), (2, 4), (1, 5), (2, 6)]])
        writes.append((i + 3, i + 4))
        future.append((i + 5, i + 6))
    assert len({x for e in writes + future for x in e}) == 8
    counts = Counter()
    for color in range(3):
        for bits in product([i for i in range(3) if i != color], repeat=hub):
            colors = bits + (color,)
            if any(colors[u] == colors[v] for u, v in old):
                continue
            for state, query in product(range(4), repeat=2):
                constraints = [e for batch, mask in ((writes, state), (future, query))
                               for j, e in enumerate(batch) if mask >> j & 1]
                if all(colors[u] != colors[v] for u, v in constraints):
                    counts[state, query] += 1
    for state, query in product(range(4), repeat=2):
        expected = 3 * 2 ** (4 - state.bit_count() - query.bit_count())
        assert counts[state, query] == survives(state, query) * expected
    print(f"Two physical cells: {counts[0, 0]} initial colorings, 16 continuations")


def transform(values, matrix, modulus=None):
    """Apply a two-by-two matrix to each bit of a row vector."""
    a, b = matrix[0]
    c, d = matrix[1]
    result = list(values)
    step = 1
    while step < len(result):
        for i in range(len(result)):
            if i & step:
                continue
            x, y = result[i], result[i + step]
            u, v = a*x + c*y, b*x + d*y
            if modulus:
                u, v = u % modulus, v % modulus
            result[i], result[i + step] = u, v
        step *= 2
    return result


def all_tables():
    w, n = 2, 4
    records = list(product(range(n), range(1 << w)))
    effects = Counter()
    observed = set()
    for batch in product(records, repeat=n):
        state = table(batch, w)
        direct = sum(1 << (w * j + b) for j in range(n) for b in range(w)
                     if any(a == j and x >> b & 1 for a, x in batch))
        assert direct == state
        effects[state] += 1
        observed.add(two_values(batch, w))
    count = 1 << (n * w)
    assert len(effects) == count
    kernel, inverse = ((1, 1), (1, 0)), ((0, 1), (1, -1))
    for state in range(count):
        assert table([(i, (state >> (w*i)) & 3) for i in range(n)], w) == state
        delta = [int(y == state) for y in range(count)]
        answers = [survives(state, q) for q in range(count)]
        assert transform(delta, kernel) == answers
        assert transform(answers, inverse) == delta
        assert transform(answers, inverse, 3) == delta
        recovered = sum((1 - answers[1 << b]) << b for b in range(n * w))
        assert recovered == state
    print(f"Width two: {effects.total()} lists, {len(effects)} effects,"
          f" {count**2} table/test pairs")
    print(f"Two formats: {len(observed)} effects from lists,"
          f" {count**2} from arrays, {n*w*2} bits at capacity")


def has_collision(messages):
    """Batcher's bitonic sorting network and adjacent comparisons."""
    values = list(messages)
    k = len(values)
    assert k and k & (k - 1) == 0
    width = 2
    while width <= k:
        stride = width // 2
        while stride:
            for i in range(k):
                j = i ^ stride
                if j > i and (values[i] > values[j]) != bool(i & width):
                    values[i], values[j] = values[j], values[i]
            stride //= 2
        width *= 2
    assert values == sorted(messages)
    return any(x == y for x, y in zip(values, values[1:]))


def instance(js, xs, ys):
    """Return one arbitrary list, the reference list and a direct verifier."""
    h = len(js)
    batch = list(zip(js, xs, strict=True))
    reference = list(enumerate(ys))
    tag = len(set(js)) == h and all(xs[i] == ys[j] for i, j in enumerate(js))
    return batch, reference, tag


def repeat_blocks(batch, reference, tag, a, b):
    """Use 2^b blocks. Test both a bounded and an unrestricted message."""
    h, w, blocks = 1 << a, a + b, 1 << b
    states, lists, short, raw = set(), [], [], []
    for mask in range(1 << blocks):
        full = tuple((j + h * r, (1 << (w-1)) | x)
                     for r in range(blocks)
                     for j, x in (batch if mask >> r & 1 else reference))
        t = table(full, w)
        states.add(t)
        lists.append(full)
        # Exact but retains a bit of order.
        short.append((t, full[0][0] & 1))
        raw.append(full)
    assert len(states) == (1 if tag else 1 << blocks)
    assert has_collision(short) == tag
    if tag:
        assert all(sorted(x) == sorted(lists[0]) for x in lists)
        assert len({j for j, _ in lists[0]}) == 1 << w
    return tag and not has_collision(raw)


def signed_tests(batch, reference, tag, w):
    """Verify the two scalar contractions without assuming valid tags."""
    h = 1 << w
    sparse = set(batch)
    two = two_values(batch, w)
    goal = two_values(reference, w)
    assert (two == goal) == tag
    s1 = s2 = 0
    for selector in range(1 << h):
        sign = (-1) ** selector.bit_count()
        test = {e for j, e in enumerate(reference) if selector >> j & 1}
        s1 += sign * int(sparse.isdisjoint(test))
        # Forbid the other value at every position. In selected rows
        # forbid both values. The test only sees output cells.
        q = ((1 << (2*w*h)) - 1) ^ goal
        for j in range(h):
            if selector >> j & 1:
                q |= ((1 << (2*w)) - 1) << (j*2*w)
        s2 += sign * survives(two, q)
    assert s1 == s2 == int(tag)


def tagged_cases():
    tested = positive = raw_misses = 0
    for js, xs, ys in product(product(range(2), repeat=2), repeat=3):
        batch, reference, tag = instance(js, xs, ys)
        dummy = [(2, 0), (3, 0)]
        left = [(j, x | 2) for j, x in batch] + dummy
        right = [(j, x | 2) for j, x in reference] + dummy
        assert (table(left, 2) == table(right, 2)) == tag
        signed_tests(batch, reference, tag, 1)
        raw_misses += repeat_blocks(batch, reference, tag, 1, 1)
        positive += tag
        tested += 1
    assert (tested, positive, raw_misses) == (64, 8, 4)
    print(f"One-bit tags: {tested} cases, {positive} accepted,"
          f" {raw_misses} missed by raw list equality across four choices")

    # Without the leading marker, both an empty row and a zero word
    # leave the same array on a missing address.
    batch, reference, tag = instance((0, 0), (0, 0), (0, 0))
    assert not tag and table(batch, 1) == table(reference, 1)
    assert table([(j, 2) for j, _ in batch], 2) != table([(j, 2) for j, _ in reference], 2)

    rng = Random(5463)
    counts = Counter()
    for i in range(1200):
        js = list(range(4))
        rng.shuffle(js)
        ys = [rng.randrange(4) for _ in js]
        if i % 3 == 1:
            js[0] = js[1]
        xs = [ys[j] for j in js]
        if i % 3 == 2:
            xs[0] ^= 1
        batch, reference, tag = instance(js, xs, ys)
        signed_tests(batch, reference, tag, 2)
        repeat_blocks(batch, reference, tag, 2, 2)
        counts[tag] += 1
    assert counts[True] == 400
    print(f"Two-bit tags: {counts.total()} cases, {counts[True]} accepted,"
          " 16 block choices each, both signed sums checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    physical_cells()
    all_tables()
    tagged_cases()
    check_fixed()
