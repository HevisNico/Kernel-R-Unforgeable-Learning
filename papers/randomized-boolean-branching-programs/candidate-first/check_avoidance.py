"""Finite tests of the Toeplitz conditional computations and interval decoder."""

from fractions import Fraction
from functools import cache
from itertools import product
from math import ceil, comb

from check_setup import cells, solutions


def integer(bits):
    return sum(b << i for i, b in enumerate(bits))


def multiply(a, t):
    z = 0
    while t:
        if t & 1:
            z ^= a
        t >>= 1
        a <<= 1
    return z


def conditional(r, mstar, m, y, systems, prefix):
    """Return conditional E[C], E[C^2], E[|ker P|] using affine elimination."""
    end = r + mstar - 1
    fixed = min(len(prefix), end)
    a = integer(prefix[:end])
    rows = [sum(((a >> (r - 1 + i - l)) & 1) << l for l in range(r))
            for i in range(mstar)]
    pairs = [left + [(z << r, bit) for z, bit in right]
             for left, right in product(systems, repeat=2)]

    def total(width, parts, extra):
        return sum(solutions(width, part + extra) for part in parts)

    if fixed == end:
        bits = prefix[end:end + m]
        rhs = integer(bits) ^ y
        output = [(rows[i], (rhs >> i) & 1) for i in range(len(bits))]
        equal = [(z ^ (z << r), 0) for z in rows[:m]]
        denominator = 1 << (m - len(bits))
        first = Fraction(total(r, systems, output), denominator)
        second = Fraction(total(2 * r, pairs, output + equal), denominator)
        kernel = solutions(r, [(z, 0) for z in rows])
        return first, second, kernel

    first = Fraction(total(r, systems, []), 1 << m)
    second = first  # The diagonal, with only one match required.
    kernel = Fraction(1)  # The zero vector.
    for j in range(r):
        valuation = [(1 << i, int(i == j)) for i in range(j + 1)]
        known = max(0, fixed + j - (r - 1))
        l = min(known, m)
        conditions = valuation + [(z, 0) for z in rows[:l]]
        paired = [(z ^ (z << r), bit) for z, bit in conditions]
        second += Fraction(total(2 * r, pairs, paired), 1 << (2 * m - l))
        l = min(known, mstar)
        conditions = valuation + [(z, 0) for z in rows[:l]]
        kernel += Fraction(solutions(r, conditions), 1 << (mstar - l))
    return first, second, kernel


def check_group(r, mstar, m, y, weight):
    end = r + mstar - 1
    b = end + mstar
    # Prefix fixes input bit 2 to zero. Last read accepts iff the mask is one.
    systems = list(cells(r, 0, 2, 0, r, 2))
    inputs = range(1 << r)
    points = [t for t in inputs if not t & 4 and t & 3 == 3]
    assert sum(solutions(r, eqs) for eqs in systems) == len(points)
    nu = Fraction(len(points), 1 << m)

    def exhaustive(word):
        a = integer(word[:end])
        c = integer(word[end:])
        image = [multiply(a, t) >> (r - 1) for t in inputs]
        count = sum((image[t] ^ c) % (1 << m) == y for t in points)
        kernel = sum(w % (1 << mstar) == 0 for w in image)
        return count, count**2, kernel

    @cache
    def sums(prefix):
        if len(prefix) == b:
            return exhaustive(prefix)
        return tuple(x + y for x, y in zip(sums(prefix + (0,)), sums(prefix + (1,))))

    @cache
    def length(prefix):
        triple = conditional(r, mstar, m, y, systems, prefix)
        den = 1 << (b - len(prefix))
        assert tuple(x * den for x in triple) == sums(prefix)
        first, second, kernel = triple
        rank_charge = Fraction(kernel, 1 << (r - mstar)) - 1
        # The weight is chosen for the small instance. The large-n cutoff
        # and the group size in the theorem are not used in this test.
        return den * (rank_charge + weight * (second - 2 * nu * first + nu**2))

    def decode(index):
        if index >= length(()):
            return (0,) * b
        prefix = ()
        while len(prefix) < b:
            left = length(prefix + (0,))
            bit = int(index >= left)
            if bit:
                index -= left
            prefix += (bit,)
        return prefix

    for size in range(b + 1):
        for prefix in product(range(2), repeat=size):
            length(prefix)
    saved = b - (ceil(length(())) - 1).bit_length()
    assert saved > 0
    encoded = full_rank = 0
    start = Fraction()
    for word in product(range(2), repeat=b):
        size = length(word)
        if size >= 1:
            index = ceil(start)
            assert index < 1 << (b - saved)
            assert decode(index) == word
            encoded += 1
            full_rank += int(sums(word)[2] == 1 << (r - mstar))
        start += size
    assert start == length(()) and encoded > 0
    print(f"r={r}, m*={mstar}, m={m}: {2**(b + 1)-1} prefixes, {encoded} round trips,"
          f" {full_rank} with full rank, {saved} bits saved.")
    return full_rank


def budget():
    cases = 0
    for u in (3, 5, 8, 12, 16):
        for n in (33, 65, 103, 128, 200):
            N = 1 << (((16 * n) << u) - 1).bit_length()
            j = N >> u
            header = 4 * n + (comb(N, j) - 1).bit_length()
            assert j * (u + 3) - header >= 16 * n
            cases += 1
    print(f"All {cases} subset-index budgets save at least 16n bits after the header.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    count = check_group(5, 3, 1, 0, Fraction(1, 4))
    count += check_group(6, 3, 3, 5, Fraction(1, 4))
    count += check_group(7, 2, 2, 2, Fraction(1, 4096))
    assert count > 0
    budget()
