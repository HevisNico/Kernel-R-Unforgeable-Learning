"""Independent row-elimination check for Sections 4 and 5, using Python 3.10+.

Enumerate the two produced truth tables without normalizing the first gate.
Bit i of a column is its value at selector i. No SAT oracle is used.
"""
from collections import Counter
from itertools import combinations_with_replacement, product


POINTS = range(16)
ONE = (1 << 16) - 1
BITS = [sum(((i >> k) & 1) << i for i in POINTS) for k in range(4)]


def parity(mask):
    return mask.bit_count() & 1


AFFINE = {sum((parity(a & i) ^ c) << i for i in POINTS)
          for a, c in product(POINTS, range(2))}


def check_plane(g, columns, exposed):
    """Test the polarization and column identities in the original coordinates."""
    def value(i):
        return (g >> i) & 1

    units = (1, 2, 4, 8)
    matrix = [sum((value(a ^ b) ^ value(a) ^ value(b) ^ value(0)) << j
                  for j, b in enumerate(units)) for a in units]
    kernel = {i for i in POINTS if all(parity(row & i) == 0 for row in matrix)}
    plane = {i for i in POINTS if exposed >> i & 1}
    assert len(kernel) == 4 and {i ^ min(plane) for i in plane} == kernel
    assert any(parity(f) for f in columns)
    for f in set(columns):
        v = sum(parity(bit & f) << j for j, bit in enumerate(BITS))
        for i in plane:
            assert (v ^ (parity(f) * i)) in kernel


def inspect(g, h):
    columns = [u & v for u, v in combinations_with_replacement([ONE, *BITS, g, h], 2)]
    pivots = {}
    covered = 0
    for i in POINTS:
        row = sum(((v >> i) & 1) << col for col, v in enumerate(columns))
        relation = 1 << i
        while row and (key := row.bit_length()) in pivots:
            value, witness = pivots[key]
            row ^= value
            relation ^= witness
        if row:
            pivots[row.bit_length()] = row, relation
        else:
            assert relation in AFFINE
            assert all(not parity(relation & col) for col in columns)
            covered |= relation
    # Each dependent row gives a new relation with its own leading index.
    # Their supports cover precisely the indices occurring in some relation.
    exposed = ONE ^ covered
    if len(pivots) == 14 and exposed:
        check_plane(g, columns, exposed)
    return len(pivots), exposed.bit_count()


def main():
    first = {u & v for u, v in product(AFFINE, repeat=2)}
    assert len(AFFINE) == 32 and AFFINE <= first and len(first) == 172
    tests = planes = 0
    for g in sorted(first):
        forms = AFFINE | {a ^ g for a in AFFINE}
        products = Counter(u & v for u, v in product(forms, repeat=2))
        histogram = Counter()
        for h, multiplicity in products.items():
            rank, count = inspect(g, h)
            histogram[rank, count] += multiplicity
            tests += 1
            planes += (rank, count) == (14, 4)
        if g in AFFINE:
            assert histogram == {(11, 0): 184, (13, 0): 840}
        else:
            assert histogram == {(13, 0): 544, (14, 0): 864, (14, 4): 1152, (16, 16): 1536}
    assert (tests, planes) == (77184, 16800)
    print("First product tables", len(first), "affine", len(AFFINE), "nonlinear", len(first - AFFINE))
    print("Distinct pairs of product tables", tests, "rank-14 planes checked", planes)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
