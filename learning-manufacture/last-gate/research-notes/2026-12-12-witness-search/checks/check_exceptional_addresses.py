"""Independent finite tests for the address construction, using only Python."""
from itertools import combinations, product
from math import comb


def mul(a, b):
    """Multiply modulo x^3 + x + 1 in the binary polynomial basis."""
    v = 0
    for _ in range(3):
        if b & 1:
            v ^= a
        a = (a << 1) ^ (11 if a & 4 else 0)
        b >>= 1
    return v


def rank(vectors):
    basis = {}
    for v in vectors:
        while v:
            k = v.bit_length()
            if k not in basis:
                basis[k] = v
                break
            v ^= basis[k]
    return len(basis)


def interpolate():
    def monomial(x, j, c):
        for _ in range(j):
            c = mul(c, x)
        return c

    counts = []
    for size in (4, 5):
        cases = 0
        for points in combinations(range(8), size):
            cols = [sum(monomial(x, j, c) << (3 * i) for i, x in enumerate(points))
                    for j in range(4) for c in (1, 2, 4)]
            assert rank(cols) == 12
            cases += 1
        counts.append(cases)
    print("Cubic evaluation subsets of sizes 4 and 5", counts)


def selectors():
    # Two projected bits, four labels, and one fixed offset from the inactive layers.
    total = 0
    for payload in product(range(4), repeat=4):
        for label, offset, a, bit in product(range(4), range(4), range(4), range(2)):
            value = payload[label] ^ offset
            actual = int(label == a) * (payload[a] >> bit & 1)
            formal = int(label == a) * ((value ^ offset) >> bit & 1)
            assert actual == formal
            total += 1
    print("Selected bits with fixed offsets", total)


def mixed_differences():
    # Each corner may use a different local table. Only the original corner uses
    # all three original input bits. Its full binary mixed difference equals one.
    total = 0
    corners = tuple(product(range(2), repeat=3))
    for table in range(256):
        if table.bit_count() % 2 == 0:
            continue
        for alt in corners:
            parity = 0
            for orig in corners:
                eight = 0
                for c, corner in enumerate(corners):
                    values = tuple(alt[i] if corner[i] else orig[i] for i in range(3))
                    index = sum(bit << i for i, bit in enumerate(values))
                    local = table if c == 0 else (73 * c + 29 * table) % 256
                    eight ^= local >> index & 1
                    # A product observing only the first two addressed slots.
                    eight ^= (values[0] ^ corner[0]) & (values[1] ^ corner[1])
                parity ^= eight
            assert parity == 1
            total += 1
    print("Mixed differences at the original corner", total)


def linked_lists():
    # Eight names with four two-bit projections.
    words = [(2*x+y, 2*x+z, 2*y+z, 2*(x^y)+(y^z))
             for x, y, z in product(range(2), repeat=3)]
    pairs = tuple(combinations(range(4), 2))
    peak = 0
    for lists in product(pairs, repeat=4):
        survivors = [w for w in words if all(x in line for x, line in zip(w, lists))]
        peak = max(peak, len(survivors))
    assert peak == 2
    print("Toy list systems", len(pairs)**4, "peak", peak)

    # Exhaust maximal collections on every subset of an eight-cell grid.
    # Each slot has a name constraint and a capacity of two per label.
    cells = tuple((x, (x + 2 * y) % 4) for x, y in product(range(4), range(2)))
    tested = 0
    saturated = 0
    for state in product(range(3), repeat=len(cells)):
        chosen = [cells[i] for i, a in enumerate(state) if a == 2]
        rest = [cells[i] for i, a in enumerate(state) if a == 1]

        def admissible(seq):
            return all(len({x[i] for x in seq}) == len(seq)
                       and sum(x[i] < 3 for x in seq) <= 2 for i in range(2))

        if not admissible(chosen) or any(admissible(chosen + [x]) for x in rest):
            continue
        for x in rest:
            used = any(x[i] == y[i] for y in chosen for i in range(2))
            full = any(x[i] < 3 and sum(y[i] < 3 for y in chosen) == 2 for i in range(2))
            assert used or full
            saturated += int(not used)
        tested += 1
    assert saturated > 0
    print("Maximal collections", tested, "hits needing capacity", saturated)

    for inc in product((False, True), repeat=9):
        every_choice = all(any(inc[3*i+a] for i, a in enumerate(layers))
                           for layers in product(range(3), repeat=3))
        some_slot = any(all(inc[3*i+j] for j in range(3)) for i in range(3))
        assert every_choice == some_slot
    print("Layer quantifiers", 2**9)


def counts():
    for w in product(range(6), repeat=6):
        assert sum(w)**2 - sum(x*x for x in w) >= (sum(w) - max(w))**2
    print("Weighted collision cases", 6**6)
    tested = 0
    for a in range(2):
        for e, f in product(range(9-a-1, 10), repeat=2):
            for u, v in product(range(e+1), range(f+1)):
                if u+v > 6-a:
                    continue
                assert max(0, u-(e-5)) + max(0, v-(f-5)) <= 4
                tested += 1
    print("Five-block choices", tested)
    for m, r in product(range(1, 21), range(1, 61)):
        u = (m+r+1)**2
        s = 4*u
        assert sum(1 << (2*j*m + j*(j+1)) for j in range(1, r+1)) < (1 << u)
        assert comb(s, r) < (1 << (s-r-u))
    print("Encoding and sampling bounds", 1200)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    interpolate()
    selectors()
    mixed_differences()
    linked_lists()
    counts()
