"""Small exact checks for Rank-one changes of a linear sampler, Python 3.10+."""

from collections import Counter
from fractions import Fraction
from itertools import combinations


def dot(a, x):
    return (a & x).bit_count() & 1


def evaluate(rows, x):
    return sum(dot(row, x) << j for j, row in enumerate(rows))


def rank(rows):
    pivots = {}
    for value in rows:
        while value:
            pivot = value.bit_length()
            if pivot not in pivots:
                pivots[pivot] = value
                break
            value ^= pivots[pivot]
    return len(pivots)


def independent(rows, count):
    selected = []
    for row in rows:
        if rank(selected + [row]) > len(selected):
            selected.append(row)
            if len(selected) == count:
                return selected
    raise AssertionError("Too few independent vectors")


def product(a, b, u):
    modulus = {2: 0b111, 3: 0b1011, 4: 0b10011}[u]
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        if a >> u:
            a ^= modulus
        b >>= 1
    return out


def interpolate(values, x, u):
    """Lagrange interpolation through points 0,...,len(values)-1."""
    out = 0
    for i, y in enumerate(values):
        for j in range(len(values)):
            if j != i:
                inverse = next(b for b in range(1, 1 << u)
                               if product(b, i ^ j, u) == 1)
                y = product(product(y, x ^ j, u), inverse, u)
        out ^= y
    return out


def linear_rows(function, m, size):
    columns = [function(1 << i) for i in range(m)]
    return [sum(((value >> j) & 1) << i for i, value in enumerate(columns))
            for j in range(size)]


def blocks(m, r, t):
    w = (m + t - 1) // t
    q = 1 << r
    d = t * w - m
    parts = [r] * (w // r)
    parts[0] += w % r
    widths = [w - int(i < d) for i in range(q - 1)]

    def encode(message):
        values = []
        for width in widths[:t]:
            values.append(message & ((1 << width) - 1))
            message >>= width
        assert message == 0
        encoded = 0
        pos = 0
        for j, width in enumerate(widths):
            word = 0
            offset = 0
            for u in parts:
                symbols = [(y >> offset) & ((1 << u) - 1) for y in values]
                word |= interpolate(symbols, j, u) << offset
                offset += u
            if j < t:
                assert word == values[j]
            assert word < 1 << width
            encoded |= word << pos
            pos += width
        return encoded

    labels = [i + 1 for i, width in enumerate(widths) for _ in range(width)]
    controls = linear_rows(encode, m, len(labels))
    assert rank(controls) == m and all(controls)
    assert len(labels) == m + (q - 1 - t) * w
    return labels, controls


def adapt(controls, base, m):
    """Exhaust small spaces to choose the witnesses and the transvections."""
    remaining = list(controls)
    witnesses = []
    while remaining:
        v = max(range(1 << m), key=lambda x: sum(dot(b, x) for b in remaining))
        new = [b for b in remaining if not dot(b, v)]
        assert len(new) * 2 <= len(remaining)
        witnesses.append(v)
        remaining = new
    assert rank(witnesses) == len(witnesses) <= len(controls).bit_length()
    kernel = independent((x for x in range(1 << m) if not evaluate(base, x)),
                         len(witnesses))
    moves = []

    def transform(x):
        for mask, direction in moves:
            if dot(mask, x):
                x ^= direction
        return x

    for j, v in enumerate(witnesses):
        z = transform(kernel[j])
        mask = next(a for a in range(1 << m) if dot(a, z) and dot(a, v)
                    and not evaluate(witnesses[:j], a))
        assert not dot(mask, z ^ v)
        moves.append((mask, z ^ v))
        assert [transform(x) for x in kernel[:j + 1]] == witnesses[:j + 1]
    result = linear_rows(lambda x: evaluate(controls, transform(x)), m, len(controls))
    assert all(evaluate(kernel, b) for b in result)
    return result


def outputs(base, changes, x):
    y = evaluate(base, x)
    return {y} | {y ^ label for label, b in changes if dot(b, x)}


def verify_onto(base, changes):
    r = len(base)
    assert rank(base) == r
    for g, b in changes:
        rows = [row ^ (b if (g >> j) & 1 else 0) for j, row in enumerate(base)]
        assert rank(rows) == r


def exact(m, r, t):
    q = 1 << r
    labels, raw = blocks(m, r, t)
    # Force the repair to handle forms already in the row space.
    base = independent(raw, r)
    assert m - r >= len(raw).bit_length()
    changes = list(zip(labels, adapt(raw, base, m)))
    verify_onto(base, changes)
    choices = list(combinations(range(1, q), t))
    for group in choices:
        assert rank(b for g, b in changes if g in group) == m
    if t <= q // 2:
        for c in range(1, q):
            assert rank(b for g, b in changes if dot(g, c)) == m
    possible = Counter(len(outputs(base, changes, x)) for x in range(1, 1 << m))
    assert min(possible) >= q - t + 1

    # Delete one map. Find a deficient label set and an actual missed target.
    for j in range(len(changes)):
        rest = changes[:j] + changes[j + 1:]
        group = next(group for group in choices
                     if rank(b for g, b in rest if g in group) < m)
        forms = [b for g, b in rest if g in group]
        x = next(x for x in range(1, 1 << m) if not evaluate(forms, x))
        target = {evaluate(base, x) ^ g for g in group}
        assert len(target) == t and target.isdisjoint(outputs(base, rest, x))
        assert target & outputs(base, changes, x)
    print(f"m={m}, r={r}, t={t}: {len(changes)} changes, minimum range {min(possible)}, "
          f"{len(choices)} groups span, all deletions fail")


def transfer():
    m, r, w = 10, 2, 3
    k = (m + w - 1) // w
    base = [1 << (m - 2), 1 << (m - 1)]
    labels = [0, 1, 2, 3] * 2

    def symbol(x, point):
        value = 0
        for j in reversed(range(k)):
            value = product(value, point, w) ^ ((x >> (j * w)) & 7)
        return value

    changes = []
    for point, g in enumerate(labels):
        forms = linear_rows(lambda x: symbol(x, point), m, w)
        if g:
            changes.extend((g, b) for b in forms)
    verify_onto(base, changes)
    for target in combinations(range(4), 2):
        for y in range(4):
            assert sum(y ^ g in target for g in labels) >= k
    for x in range(1, 1 << m):
        assert sum(symbol(x, j) == 0 for j in range(8)) < k
        assert len(outputs(base, changes, x)) >= 3
    complement = [1 << j for j in range(m - r)]
    controls = complement + [row ^ complement[0] for row in base]
    assert rank(controls) == m
    for a in range(1, 1 << r):
        direct = [(a, b) for b in controls]
        verify_onto(base, direct)
        for x in range(1, 1 << m):
            y = evaluate(base, x)
            assert outputs(base, direct, x) == {y, y ^ a}
    print("Transfer: 8 repeated labels, 1023 nonzero inputs, 3 supplied shifts")


def walsh(values):
    out = values.copy()
    step = 1
    while step < len(out):
        for start in range(0, len(out), 2 * step):
            for i in range(start, start + step):
                a, b = out[i], out[i + step]
                out[i], out[i + step] = a + b, a - b
        step *= 2
    return out


def sparse_test():
    # The public map is the identity. The list is the power graph in F16.
    r, d = 16, 7
    size = 1 << r
    samples = set()
    for a in range(16):
        for b in range(16):
            c = product(a, b, 4)
            samples.add(a | (b << 4) | (c << 8) | (product(a, c, 4) << 12))
    bias = Fraction(max(map(abs, walsh([int(x in samples) for x in range(size)])[1:])),
                    len(samples))
    assert bias == Fraction(1, 8)
    differences = {x ^ y for x in samples for y in samples}
    shift = next(a for a in range(1, size, 2) if a not in differences)
    selected = {v for v in samples if v & 1}
    rows = [1 << j for j in range(r)]
    while len(rows) > d:
        current = [evaluate(rows, v) for v in selected]
        forbidden = {x ^ y for x in current for y in current}
        # In this example a coordinate vector always suffices for the quotient.
        pivot = next(i for i in reversed(range(len(rows))) if 1 << i not in forbidden)
        rows.pop(pivot)
    table = {evaluate(rows, x): x for x in selected}
    assert len(table) == len(selected)

    def test(v):
        positive = v if v & 1 else v ^ shift
        change = positive != shift and table.get(evaluate(rows, positive), 0) == positive
        return (v & 1) ^ int(change)

    values = [test(x) for x in range(size)]
    assert sum(values) == size // 2 and values[0] == 0 and values[shift] == 1
    assert all(values[x] ^ values[x ^ shift] for x in range(size))
    assert not any(values[x] for x in samples)
    errors = sum(value != (i & 1) for i, value in enumerate(values))
    assert errors == 2 * len(table) <= 1 << (d + 1)
    # At density 1/2 any admissible majorant of rejection is the indicator.
    cost = Fraction(sum(map(abs, walsh(values)[1:])), size)
    assert cost * bias >= Fraction(1, 2)
    print(f"Sparse test: {len(samples)} misses, bias {bias}, {len(table)} addresses, "
          f"{errors} flips, Fourier cost {cost}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so the checks are enabled.")
    for parameters in [(9, 3, 4), (12, 3, 4), (10, 2, 2), (8, 3, 3), (13, 3, 5)]:
        exact(*parameters)
    transfer()
    sparse_test()
