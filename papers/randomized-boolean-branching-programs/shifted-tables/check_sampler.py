"""Finite checks for the adaptive reduction using Python 3.10+ and NumPy.

The small hybrid test uses exhaustive lists. The prefix test uses direct
prefix equality in a three-bit model. See check.py for the one-point test.
These examples check individual arguments at small sizes.
"""
from functools import lru_cache, reduce
from itertools import combinations_with_replacement, product
from math import comb
from operator import xor
from random import Random

import numpy as np


def mul(a, b):
    """Multiply in GF(16) modulo X^4 + X + 1."""
    z = 0
    while b:
        if b & 1:
            z ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 19
    return z


F = range(16)
inv = {a: next(b for b in F if mul(a, b) == 1) for a in range(1, 16)}


def evaluate(coeffs, a):
    v = 0
    for c in reversed(coeffs):
        v = mul(v, a) ^ c
    return v


def lagrange_basis(i, z):
    out = 1
    for j in range(4):
        if j != i:
            out = mul(out, mul(z ^ j, inv[i ^ j]))
    return out


def words():
    """Encode every four-bit label by a degree-at-most-three polynomial over 256 seeds."""
    table = []
    for y in F:
        values = [reduce(xor, (lagrange_basis(i, z) for i in range(4)
                               if y & (1 << i)), 0) for z in F]
        assert values[:4] == [(y >> i) & 1 for i in range(4)]
        table.append([(v & b).bit_count() % 2 for v in values for b in F])
    bits = np.array(table, dtype=np.int32)
    signs = 1 - 2*bits
    gram = signs @ signs.T
    assert (gram - 256*np.eye(16)).max() <= 3*16
    return bits, signs


def hybrid():
    """All three-bit truth tables, all histories and all next choices."""
    bits, signs = words()
    f = (np.arange(256, dtype=np.int32)[:, None] >> np.arange(8)) & 1
    total, bad_count, no_light = 0, 0, 0
    for i in range(3):
        nr = 2 ** (2-i)
        for history in product(F, repeat=i):
            prefix = np.zeros(256, dtype=np.int32)
            for y in history:
                prefix = 2*prefix + bits[y]
            # Every one of the 256 truth tables, for each suffix and seed.
            index = 2*nr*prefix + np.arange(nr, dtype=np.int32)[:, None]
            f0, f1 = f[:, index], f[:, index + nr]
            corr = (f0 - f1) @ signs.T  # Numerators with denominator 256.
            # Recompute from the histogram of circuit inputs.
            hist = np.stack([np.bincount(((prefix*2 + bits[y]) * nr
                               + np.arange(nr)[:, None]).ravel(), minlength=8)
                             for y in F])
            after = f @ hist.T
            before_twice = (f0 + f1).sum(axis=(1, 2))[:, None]
            delta_twice = 2*after - before_twice
            assert np.array_equal(delta_twice, corr.sum(axis=1))
            # At eta=1/4 choose the suffix and one of 16 slots uniformly.
            # A slot outside the list returns the zero word.
            bad = 2*np.abs(delta_twice) >= nr*256
            listed = np.abs(corr) >= 64
            counts = listed.sum(axis=1)
            counts[:, 0] += nr*16 - counts.sum(axis=1)
            assert np.all(counts.sum(axis=1) == nr*16)
            light = 4*counts < nr  # Frequency below eta/16.
            assert not (bad & light).any()
            no_light += int((~light.any(axis=1)).sum())
            total += bad.size
            bad_count += int(bad.sum())
    print(f"Checked {total:,} hybrids with {bad_count:,} changes of at least 1/4.")
    assert no_light == 0
    print(f"No large change used a light word. Found {no_light} cases without a light word.")


@lru_cache(None)
def amplified(parent, child):
    """Exact ratio for masses in eighths, eight rejection attempts,
    zero on failure, and a majority over nine trials."""
    den = 8**8
    one = child * sum((8-parent)**i * 8**(7-i) for i in range(8))
    num = sum(comb(9, j)*one**j*(den-one)**(9-j) for j in range(5, 10))
    return num, den**9


def prefixes():
    """All laws on three bits with denominator eight and three one-bit blocks."""
    cases = paths = 0
    for samples in combinations_with_replacement(range(8), 8):
        active = [samples]
        for j in (2, 1, 0):
            new = []
            for group in active:
                left = tuple(x for x in group if not ((x >> j) & 1))
                right = tuple(x for x in group if (x >> j) & 1)
                a, b = amplified(len(group), len(right))
                for sub, hit in ((left, b-a), (right, a)):
                    if hit*4 < 3*b:  # The oracle may return this answer.
                        assert len(group) < 4 or 4*len(sub) <= 3*len(group)
                        new.append(sub)
            active = new
        assert active and all(len(g) < 4 for g in active)
        cases += 1
        paths += len(active)
    print(f"Checked {cases:,} laws and {paths:,} admissible paths. Final mass below 1/2.")


def add_term(poly, key, value):
    u = poly.get(key, 0) ^ value
    if u:
        poly[key] = u
    else:
        poly.pop(key, None)


def times_factor(poly, g):
    """Multiply by Y - g(X) in characteristic two."""
    out = {}
    for (i, j), v in poly.items():
        add_term(out, (i, j+1), v)
        for k, u in enumerate(g):
            add_term(out, (i+k, j), mul(v, u))
    return out


def shift(poly, a):
    """Y <- a + XY."""
    out = {}
    for (i, j), val in poly.items():
        for k in range(j+1):
            if comb(j, k) % 2:
                v = val
                for _ in range(j-k):
                    v = mul(v, a)
                add_term(out, (i+k, k), v)
    return out


def roots(poly, degree):
    """Extract polynomial roots and check the width at each level."""
    bound = max(j for i, j in poly)
    nodes = [((), poly)]
    for _ in range(degree+1):
        next_level = []
        for prefix, p in nodes:
            order = min(i for i, j in p)
            p0 = [p.get((order, j), 0) for j in range(bound+1)]
            for a in F:
                if evaluate(p0, a) == 0:
                    next_level.append((prefix+(a,), shift(p, a)))
        assert len(next_level) <= bound
        nodes = next_level
    return {g for g, p in nodes if all(j > 0 for i, j in p)}


def algebra():
    rng = Random(31)
    for _ in range(256):
        count = rng.randint(1, 6)
        factors = [tuple(rng.choice(F) for _ in range(4)) for i in range(count)]
        # Include multiple roots, shared prefixes and a power of X.
        if count > 1:
            factors[1] = factors[0][:3] + (rng.choice(F),)
        factors += [factors[0]]*rng.randrange(4)
        p = {(rng.randrange(5), 0): 1}
        for g in factors:
            p = times_factor(p, g)
        assert roots(p, 3) == set(factors)
    # In GF(16)^2, (1-t)x+tA is a dilation followed by an XOR shift.
    # At t=1 simply return the anchor.
    def scale(t, x):
        return 16*mul(t, x >> 4) + mul(t, x & 15)
    for t in F:
        if t != 1:
            assert len({scale(1 ^ t, x) for x in range(256)}) == 256
        for anchor in range(256):
            data = list(range(256))
            mask = scale(t, anchor)
            for j in range(8):
                if mask >> j & 1:
                    data = [data[i ^ (1 << j)] for i in range(256)]
            for x in range(256):
                got = data[scale(1 ^ t, x)]
                assert got == (x ^ scale(t, anchor ^ x))
    print("Verified 256 root extractions and 1,048,576 line lookups.")


def select_word(r, h, gates, outputs):
    """Sufficient polynomial-time test for an explicit sampler.

    Input wires are 0 through r-1. Wires r and r+1 are zero and one.
    Each ("and" or "xor", i, j) adds a wire reading two earlier wires.
    Outputs are ordered from low to high. Negation is XOR with wire r+1.

    Return (word, mask) as integers. The word differs from the sampler on
    at least 2**h seeds. A return value of None is inconclusive.
    """
    if not (1 <= h < r and outputs):
        raise ValueError("Expected 1 <= h < r and at least one output")
    # Record the degree bound, syntactic support, value at zero and
    # the coefficient vector on high-degree products for every wire.
    wires = [(1, 1 << i, 0, 0) for i in range(r)] + [(0, 0, 0, 0), (0, 0, 1, 0)]
    high = 0
    for op, i, j in gates:
        if not (0 <= i < len(wires) and 0 <= j < len(wires)):
            raise ValueError("Expected an earlier wire")
        a, sx, u, x = wires[i]
        b, sy, v, y = wires[j]
        support = sx | sy
        if op == "xor":
            data = (max(a, b), support, u ^ v, x ^ y)
        elif op == "and":
            degree = min(support.bit_count(), a + b)
            symbol = 0
            if degree > r - h:
                symbol = 1 << high
                high += 1
            data = (degree, support, u & v, symbol)
        else:
            raise ValueError("Unknown gate")
        wires.append(data)
    if any(not (0 <= w < len(wires)) for w in outputs):
        raise ValueError("Missing output wire")
    zero = sum(wires[w][2] << j for j, w in enumerate(outputs))
    pivots = {}
    for j, w in enumerate(outputs):
        row, mask = wires[w][3], 1 << j
        while row:
            bit = row.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = row, mask
                break
            prev, witness = pivots[bit]
            row ^= prev
            mask ^= witness
        if not row:
            return zero ^ (mask & -mask), mask
    return None


def anf_circuit(f, g):
    """Synthesize two outputs by sharing monomials on three input bits."""
    gates = [("and", 0, 1), ("and", 0, 2), ("and", 1, 2), ("and", 5, 2)]
    monomials = (4, 0, 1, 5, 2, 6, 7, 8)
    outputs = []
    for table in (f, g):
        out = 3
        for k, wire in enumerate(monomials):
            # Compute the coefficient by inclusion-exclusion modulo two.
            if sum((table >> x) & 1 for x in range(8) if x & k == x) & 1:
                gates.append(("xor", out, wire))
                out = 4 + len(gates)
        outputs.append(out)
    return gates, outputs


def low_degree():
    """Every pair of three-bit truth tables with a target of 2^2 disagreements."""
    def higher(f):
        for i in range(3):
            for x in range(8):
                if x & 1 << i:
                    f ^= ((f >> (x ^ (1 << i))) & 1) << x
        return f & sum(1 << x for x in range(8) if x.bit_count() > 1)
    high = [higher(f) for f in range(256)]
    found = only_pair = 0
    for a, b in product(range(256), repeat=2):
        candidate = select_word(3, 2, *anf_circuit(a, b))
        for mask, h in ((1, high[a]), (2, high[b]), (3, high[a] ^ high[b])):
            if h:
                continue
            found += 1
            only_pair += (mask == 3)
            seq = [(a >> x & 1) + 2*(b >> x & 1) for x in range(8)]
            y = seq[0] ^ (mask & -mask)
            assert candidate == (y, mask)
            assert sum(v != y for v in seq) >= 4
            break
        else:
            assert candidate is None
    # Use one shared degree-256 product on 256 inputs with 1,024 outputs.
    # This check avoids enumerating the 2**256 assignments.
    gates = [("and", 0, 1)]
    for i in range(2, 256):
        gates.append(("and", 257+len(gates), i))
    common = 257 + len(gates)
    outs = []
    for j in range(1024):
        gates.append(("xor", common, j % 256))
        outs.append(257+len(gates))
    assert select_word(256, 16, gates, outs) == (1, 3)
    print(f"Certified {found:,} of 65,536 pairs, including {only_pair:,} by XOR alone.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    hybrid()
    prefixes()
    algebra()
    low_degree()
