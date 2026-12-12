"""Finite tests for Kernel R, One loss with polynomially many exceptions.

The tests cover finite linear algebra, formal address changes, degree counts
and two small trace models. They do not prove the asymptotic statements.
Use Python 3.10+ without -O.
"""

from itertools import combinations, product
from random import Random


def rank(rows):
    basis = {}
    for value in rows:
        while value:
            pivot = value.bit_length()
            if pivot not in basis:
                basis[pivot] = value
                break
            value ^= basis[pivot]
    return len(basis)


def xor(values):
    result = 0
    for v in values:
        result ^= v
    return result


def address_test():
    # One background bit, three binary addresses and three binary payloads.
    # A table consists of one payload per address per slot. There are 64.
    triples = list(product(range(2), repeat=3))
    points = list(product(range(2), triples, triples))
    key = {p: 1 << j for j, p in enumerate(points)}

    def vertex(z, t, table):
        v = tuple(table[2 * i + t[i]] for i in range(3))
        return key[z, t, v]

    cubes, squares = [], []
    for table in product(range(2), repeat=6):
        for z in range(2):
            cubes.append(xor(vertex(z, t, table) for t in triples))
        for fixed, bit in product(range(3), range(2)):
            squares.append(xor(vertex(z, t, table)
                               for z in range(2) for t in triples if t[fixed] == bit))

    # All products of two arbitrary single-coordinate indicators, including
    # the background as one coordinate. The expected dimension is 47.
    def coords(z, t, v):
        return (z,) + tuple(2 * a + b for a, b in zip(t, v))

    columns = []
    for i, j in combinations(range(4), 2):
        for a in range((2, 4, 4, 4)[i]):
            for b in range((2, 4, 4, 4)[j]):
                columns.append(xor(key[p] for p in points
                                   if coords(*p)[i] == a and coords(*p)[j] == b))
    tests = cubes + squares
    assert rank(cubes) == 54
    assert rank(tests) == 81 and rank(columns) == 47 == len(points) - 81
    assert all((col & check).bit_count() % 2 == 0 for col in columns for check in tests)

    # Every fixed-address triple and background-pair difference is forced.
    targets = []
    for t in triples:
        for z in range(2):
            targets.append(xor(key[z, t, v] for v in triples))
        for fixed, bit in product(range(3), range(2)):
            targets.append(xor(key[z, t, v] for z in range(2)
                               for v in triples if v[fixed] == bit))
    assert rank(tests + targets) == 81
    assert rank(cubes + targets) > 54

    # A counterexample if one tested only triples.
    example = xor(key[z, t, v] for z, t, v in points if z & v[0] & v[1])
    assert not any((example & check).bit_count() % 2 for check in cubes)
    detected = sum((example & check).bit_count() % 2 for check in squares)
    assert detected > 0
    print("Address tests: rank 54 -> 81, kernel dimension 47,",
          detected, "paired squares detect the omitted interaction")


def cube_inputs(n):
    const = (1 << (1 << n)) - 1
    bits = []
    for i in range(n):
        block = 1 << i
        value = (1 << block) - 1
        period = (1 << (2 * block)) - 1
        bits.append((const // period) * (value << block))
    return const, bits


def degree_basis(const, bits, d):
    rows = [const]
    for j in range(1, d + 1):
        for subset in combinations(bits, j):
            row = const
            for v in subset:
                row &= v
            rows.append(row)
    return rows


def formal_fibers():
    # Ten data bits and three reserved bits. The negative set omits the
    # eight points with all ten data bits 1. Degree < 10 transfers.
    const, x = cube_inputs(13)
    positives = const
    for val in x[:10]:
        positives &= val
    negatives = const ^ positives
    t = [x[10] ^ (x[0] & x[1]), x[11] ^ (x[2] & x[3]) ^ x[4],
         x[12] ^ (x[5] & x[6]) ^ (x[7] & x[8])]
    basis = degree_basis(const, x, 3)
    ranks = []
    for address in product(range(2), repeat=3):
        cell = const
        for bit, val in zip(address, t):
            cell &= val if bit else const ^ val
        assert cell.bit_count() == 1024
        assert (cell & positives).bit_count() == 1
        full = rank(row & cell for row in basis)
        neg = rank(row & cell & negatives for row in basis)
        assert full == neg
        ranks.append(full)
    print("Formal slices: 8 exact extension checks on 8192 inputs, ranks", ranks)


def field_product(x, y):
    result = 0
    while y:
        if y & 1:
            result ^= x
        y >>= 1
        x <<= 1
        if x & 256:
            x ^= 0x11B
    return result


def binary_degree(table):
    coef = list(table)
    for i in range(8):
        for j in range(256):
            if j >> i & 1:
                coef[j] ^= coef[j ^ (1 << i)]
    return max((j.bit_count() for j, x in enumerate(coef) if x), default=0)


def field_test():
    mul = [[field_product(x, y) for y in range(256)] for x in range(256)]
    assert all(sorted(row) == list(range(256)) for row in mul[1:])
    rng = Random(9221)
    count = 0
    max_deg = 0
    for _ in range(8):
        coeff = [rng.randrange(256) for _ in range(16)]
        wave = []
        for x in range(256):
            powers = [1]
            for j in range(4):
                powers.append(mul[powers[-1]][x])
            blocks = [xor(mul[powers[j]][coeff[4*i+j]] for j in range(4)) for i in range(4)]
            val = blocks[-1]
            accum = [val]
            for a in reversed(blocks[:-1]):
                val = mul[val][powers[4]] ^ a
                accum.append(val)
            expected = 0
            for c in reversed(coeff):
                expected = mul[expected][x] ^ c
            assert val == expected
            wave.append(powers + blocks + accum)
            count += 1
        for coord in zip(*wave):
            deg = binary_degree(coord)
            max_deg = max(max_deg, deg)
            assert deg <= 4
    print("Field hash:", count, "values checked, highest completed-wire degree", max_deg)


def quad_span(wires, mask):
    return [a & b & mask for i, a in enumerate(wires) for b in wires[i:]]


def trace_test():
    const, x = cube_inputs(9)
    positive = 1 << 511
    negative = const ^ positive
    base = [const] + x
    # All degree <= 8 functions have injective restriction to N.
    assert rank(c & negative for c in degree_basis(const, x, 8)) == 511
    rng = Random(4413)

    def form(wires):
        return xor(a for a in wires if rng.getrandbits(1))

    tested = 0
    for _ in range(120):
        selector = form(base)
        if not selector & positive:
            selector ^= const
        wires = list(base)
        # Three arbitrary products interspersed with repetitions.
        for _ in range(3):
            v = form(wires) & form(wires)
            wires.extend([v, v & form([const, v])])
        s = 1
        for b in (1, 2):
            low = degree_basis(const, x, b)
            good = selector & negative
            k = rank(v & good for v in wires + low) - rank(v & good for v in low)
            if s + (k + 3)*b <= 8:
                after = wires + [form(wires) & form(wires)]
                assert rank(quad_span(after, good)) == rank(quad_span(after, selector))
                tested += 1
    assert tested >= 120
    print("Local rank test:", tested, "post-gate comparisons")

    padded = list(base)
    for i in (0, 3, 6):
        w = x[i] & x[i+1]
        padded.extend([w, w & x[i+2]])
    assert rank(quad_span(padded, negative)) == rank(quad_span(padded, const))
    cases = 0
    for mask in range(1, 1 << len(base)):
        cell = negative & xor(v for i, v in enumerate(base) if mask >> i & 1)
        for b in (1, 2):
            low = degree_basis(const, x, b)
            k = rank(v & cell for v in padded + low) - rank(v & cell for v in low)
            assert k >= 2
            cases += 1
    print("High-rank prefix with zero loss:", cases, "affine slice/degree pairs")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    address_test()
    formal_fibers()
    field_test()
    trace_test()
