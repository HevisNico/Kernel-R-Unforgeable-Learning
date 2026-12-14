"""Nonadaptive projection queries and list recovery. Python 3.10+.

Use an odd prime p. The caller supplies randbelow and the selector.
The selector gets ordered supports only. Draws in the decoder proof
are independent and uniform. A test may substitute a fixed seed.
"""
from itertools import product

from odd import active, combine, formula, disjunction, accepts


def both(s, x, y):
    return disjunction(s, x[::-1], y[::-1])[::-1]


def add(s, left, right):
    """Little-endian one-hot bits. Return the low bits and final carry."""
    carry = (s.one, s.zero)
    result = []
    for a, b in zip(left, right, strict=True):
        # For a half adder, OR minus AND equals XOR in integer bits.
        def half(x, y):
            hi = both(s, x, y)
            lo = s.new()
            s.gates.append((hi[1], lo, disjunction(s, x, y)[1]))
            inv = s.new()
            s.gates.append((lo, inv, s.one))
            return (inv, lo), hi

        ab, x = half(a, b)
        low, y = half(ab, carry)
        result.append(low)
        carry = disjunction(s, x, y)
    return result, carry


def project(p, a, clauses, target, prefix=()):
    """CNF and dot(a, word) == target modulo p in O(m + n log p) gates."""
    if p < 3 or not 0 <= target < p or any(not 0 <= t < p for t in a):
        raise ValueError('Bad projection')
    s, bits = formula(len(a), clauses, prefix)
    width = p.bit_length()+1
    zero = (s.one, s.zero)
    total = [zero]*width
    offset = [zero[::-1] if ((1 << width)-p) >> j & 1 else zero
              for j in range(width)]
    for coeff, bit in zip(a, bits):
        addend = [bit if coeff >> j & 1 else zero for j in range(width)]
        raw, _ = add(s, total, addend)
        reduced, geq = add(s, raw, offset)
        total = [disjunction(s, both(s, geq, r), both(s, geq[::-1], w))
                 for r, w in zip(reduced, raw)]
    for j, bit in enumerate(total):
        s.gates.append((bit[target >> j & 1], s.zero, s.one))
    return s


def request(p, a, clauses, selector):
    order = combine([project(p, a, clauses, i) for i in range(p)])
    return order.labels.get(selector(order.base), 0)


def affine(v, t, p):
    return (v[0]+sum(x*y for x, y in zip(v[1:], t, strict=True))) % p


def plan(n, p, randbelow):
    """Generate every query before observing any answers."""
    columns = [tuple(randbelow(p) for _ in range(4)) for _ in range(n)]
    for t in product(range(p), repeat=3):
        base = [affine(col, t, p) for col in columns]
        for i in range(n):
            u = randbelow(p)
            a = base.copy()
            a[i] = (a[i]+u) % p
            yield i, t, u, tuple(a)


def decode(n, p, clauses, transcript):
    """Rows are (bit position, triple, shift, returned label)."""
    table = [active(p, y) for y in range(p)]
    for v in product(range(p), repeat=4):
        difference = [0]*n
        for i, t, u, j in transcript:
            y = affine(v, t, p)
            difference[i] += (j not in table[(y+u) % p]) - (j not in table[y])
        word = tuple(int(d > 0) for d in difference)
        if accepts(word, clauses):
            return word
    return None
