"""One example from the paper, and exact checks on small anonymous rings.

Python 3.10+ and the standard library. The large trial is a reproducible
illustration. The error bounds come from the inequalities, not that trial.
"""
from fractions import Fraction as F
from itertools import product
from math import exp, log, sqrt
from random import Random


def small_rings():
    """Average over all presentations, including repeated ones."""
    d = 4
    rings = list(product((-1, 1), repeat=d))
    size = len(rings)

    def presentations(y):
        for start, direction, polarity in product(range(d), (-1, 1), (-1, 1)):
            yield tuple(polarity*y[(start + direction*i) % d] for i in range(d))

    def kernel(r):
        # Integer weights for the number of matches under each alignment.
        num, den = r.numerator, r.denominator
        weights = [(den+num)**k * (den-num)**(d-k) for k in range(d+1)]
        return [[F(sum(weights[sum(i == j for i, j in zip(x, g))]
                       for g in presentations(y)), 4*d*(2*den)**d)
                 for y in rings] for x in rings]

    def multiply(left, right):
        return [[sum(x*y for x, y in zip(row, col)) for col in zip(*right)]
                for row in left]

    step = kernel(F(1, 2))
    cut = kernel(F(0))
    triple = kernel(F(1, 8))
    assert all(sum(row) == 1 for row in step)
    assert multiply(multiply(step, step), step) == triple
    assert multiply(step, cut) == multiply(cut, step) == cut
    # Two consecutive three-step gaps. Conditional means and the truncated
    # mixture bound do not require the two likelihoods to be independent.
    total = cross = truncated = risk = episode = F(0)
    for i, j, k in product(range(size), repeat=3):
        p = triple[i][j]*triple[j][k]/size
        l1, l2 = cut[i][j]/triple[i][j], cut[j][k]/triple[j][k]
        alt = (l1+l2)/2
        total += p
        cross += p*(l1-1)*(l2-1)
        truncated += p*sum(l for l in (l1, l2) if l <= F(3, 2))/2
        risk += p*min(1, alt)
        episode += p*min(1, (1+alt)/2)
    assert total == 1 and cross == 0
    assert risk >= truncated - F(7, 8)  # sqrt(3/4) < 7/8
    # By reversal symmetry the likelihood test has equal miss rates.
    assert episode/2 == F(1, 4)+risk/4
    print(f"Two adjacent gaps, d=4: D={risk}, episode error={episode/2}")


def bounds():
    for s in (1, 2):
        v = 1/sqrt(8*s)
        rate = ((1+v)*log(1+v) + (1-v)*log(1-v))/(2*log(2))
        print(f"Branches={s}: leading Kb/d^(3/4) at one step {1/(16*s*log(2)):.9f}, "
              f"Kb/d at two {rate:.9f}")
    n = int(exp(sqrt(D)/16))
    eps = exp(-sqrt(D)/8)
    p = exp(-M*A*A/8)
    survive = 1-n*(eps+p)
    conditional = 4*D*p/(1-n*(2*eps+p))
    assert n == 2980 and n*eps < .000336 and n*p < .000001
    assert survive > .99966 and 4*D*p < conditional < .000020
    print(f"d={D}, N={n}, window={M}, bits={64*38}")
    print(f"Rounded bounds: ordinary loss <= {n*eps:.10g}, window loss <= {n*p:.10g}")
    print(f"Survival >= {survive:.10f}, donor pass <= {4*D*p:.10g}")
    print(f"Conditional donor pass <= {conditional:.10g} (rounded)")


# Four parallel byte codes. In each, sum y_i = sum i*y_i = 0 over GF(256).
# Two distinct missing indices give an invertible two-by-two system.
# This is a systematic way of supplying the any-62 property of page 6.
def mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x & 256:
            x ^= 0x11d
        y >>= 1
    return z


TABLE = [bytes(mul(i, j) for j in range(256)) for i in range(256)]
assert all(len(set(row)) == 256 for row in TABLE[1:])


def scale(i, value):
    return int.from_bytes(value.to_bytes(4, 'little').translate(TABLE[i]), 'little')


def sums(pairs):
    a = b = 0
    for i, value in pairs:
        a ^= value
        b ^= scale(i, value)
    return a, b


def encode(window):
    row = [(i, (window >> (32*i)) & 0xffffffff) for i in range(62)]
    a, b = sums(row)
    # 62 + 63 = 1 in the field.
    x = b ^ scale(63, a)
    row.extend([(62, x), (63, a ^ x)])
    assert sums(row) == (0, 0)
    return row


def decode(row):
    # A missing label means some other label occurs twice. Try dropping
    # each occurrence of that duplicate. Otherwise correct a changed value.
    labels = [i for i, _ in row]
    missing = set(range(64)) - set(labels)
    if missing:
        j, = missing
        for pos, index in enumerate(labels):
            if labels.count(index) == 2:
                rest = row[:pos] + row[pos+1:]
                a, b = sums(rest)
                if scale(j, a) == b:
                    row = rest + [(j, a)]
                    break
    else:
        a, b = sums(row)
        if a:
            j, = (i for i in range(64) if scale(i, a) == b)
            row = [(i, y ^ a if i == j else y) for i, y in row]
    assert len(set(i for i, _ in row)) == 64 and sums(row) == (0, 0)
    return sum(value << (32*i) for i, value in row if i < 62)


D = 16384
M = 62*32
A = D**(-1/8)
MASK = (1 << D)-1
WINDOW = (1 << M)-1


def reverse(x):
    return int(format(x, f"0{D}b")[::-1], 2)


def agrees(pattern, ring, length, threshold):
    # Use both polarities at once. Stop on the first passing alignment.
    mask = (1 << length)-1
    for y in (ring, reverse(ring)):
        doubled = (y << D) | y
        for i in range(D):
            mismatches = (pattern ^ ((doubled >> i) & mask)).bit_count()
            if abs(length - 2*mismatches) >= threshold:
                return True
    return False


def turnover():
    rng = Random(20270101)

    def bits(k):
        return sum(int(2*rng.random()) << i for i in range(k))

    def branch(parent):
        noise = bytearray(D//8)
        for i in range(D):
            if rng.random() < (1-A)/2:
                noise[i//8] |= 1 << (i % 8)
        x = parent ^ int.from_bytes(noise, 'little')
        if bits(1):
            x = reverse(x)
        if bits(1):
            x ^= MASK
        shift = bits(14)
        return ((x >> shift) | (x << (D-shift))) & MASK

    parent = bits(D)
    slots = list(range(64))
    row = encode(parent & WINDOW)
    for j in range(64):
        for label in (j, (j+1) % 64):
            changed = row.copy()
            changed[j] = (label, row[j][1] ^ 0x55555555)
            assert decode(changed[::-1]) == parent & WINDOW
    for step in range(1, 66):
        x, y = branch(parent), branch(parent)
        choice = bits(1)
        incoming = (x, y)[choice]
        if step <= 64:
            slots[step-1] = step+63
            row[step-1] = (bits(6), bits(32))
        window = decode(row[::-1])
        assert window == parent & WINDOW
        assert agrees(x, y, D, D**.75/2)
        assert agrees(window, incoming, M, M*A/2)
        if step == 65:
            other = bits(D)
            x2, y2 = branch(other), branch(other)
            assert not agrees(x, y2, D, D**.75/2)
            assert agrees(x2, y2, D, D**.75/2)
            assert not agrees(window, (x2, y2)[choice], M, M*A/2)
        parent = incoming
        row = encode(parent & WINDOW)
    assert set(slots).isdisjoint(range(64))
    print("Fixed trial: 64 sockets replaced, 65 intact returns")
    print("Step 65, ordinary gate on original / one / both: yes / no / yes")
    print("Step 65, local window on original / both: yes / no")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    small_rings()
    bounds()
    turnover()
