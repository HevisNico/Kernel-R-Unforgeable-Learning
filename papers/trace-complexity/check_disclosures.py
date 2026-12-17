"""Finite checks for The cost of sampling after a disclosure.

Use python3 -B check_disclosures.py with Python 3.10+ and assertions on.
No imports from the other drafts. Coordinates start at the low bit.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def parity(x):
    return x.bit_count() & 1


def apply(rows, x):
    return sum(parity(mask & x) << j for j, mask in enumerate(rows))


def rank2(rows):
    pivots = {}
    for value in rows:
        while value:
            pivot = value.bit_length()
            if pivot not in pivots:
                pivots[pivot] = value
                break
            value ^= pivots[pivot]
    return len(pivots)


def check_all_releases():
    # U = bits 0..2, V = bits 3..5. Store each fiber as a 64-bit set.
    answers = [sum(parity(row & x) << x for x in range(64)) for row in range(64)]
    label_slices = [255 << (8 * v) for v in range(8)]
    matrices = leaves = 0

    def visit(rows, sets):
        nonlocal matrices, leaves
        r = len(rows)
        l = rank2(row & 7 for row in rows)
        t = 3 - r + l
        assert t >= l
        matrices += 1
        leaves += len(sets)
        for cell in sets:
            assert cell.bit_count() == 1 << (6 - r)
            sizes = [(cell & group).bit_count() for group in label_slices
                     if cell & group]
            assert len(sizes) == 1 << t
            assert min(sizes) == max(sizes) == 1 << (3 - l)
        if r == 3:
            return
        for row in range(1, 64):
            yes = answers[row]
            if (sets[0] & yes) in (0, sets[0]):
                continue
            assert rank2((*rows, row)) == r + 1
            children = [piece for cell in sets for piece in (cell & ~yes, cell & yes)]
            visit((*rows, row), children)

    visit((), [(1 << 64) - 1])
    assert matrices == 1 + 63 + 63*62 + 63*62*60
    print(f"Linear releases: {matrices} full-row-rank ordered matrices, "
          f"{leaves} nonempty fibers")


def check_two_rules():
    # All pairs of two-bit full-rank releases on two P bits and two V bits.
    matrices = [rows for rows in product(range(16), repeat=2) if rank2(rows) == 2]
    outputs = {rows: tuple(apply(rows, x) for x in range(16)) for rows in matrices}
    counts = Counter()
    for a, b in product(matrices, repeat=2):
        rank = rank2(i ^ j for i, j in zip(a, b))
        same = sum(i == j for i, j in zip(outputs[a], outputs[b]))
        assert same == 1 << (4 - rank)
        counts[rank] += 1
    print(f"Full joint TV: {sum(counts.values())} pairs of rules, "
          f"ranks {sorted(counts)}")


def check_adaptive():
    # n=8, B_0=<11111111,1,2>, H_1=12, H_2=48. One flag step
    # removes bit 0 and the second removes bit 1 from the basis.
    groups = defaultdict(list)
    for p, free, j, z in product(range(4), range(2), range(2), range(2)):
        x = p ^ (255 * free) ^ (12 * j) ^ (48 * z)
        answer = j if z == 0 else p & 1
        groups[z, answer].append((x, j + 2*z))
    assert len({x for leaf in groups.values() for x, _ in leaf}) == 32
    for (z, answer), leaf in groups.items():
        labels = Counter(v for x, v in leaf)
        assert len(leaf) == 8 and len(labels) == 1 << z
        assert set(labels.values()) == {8 >> z}
        for i in range(8):
            assert sum(x >> i & 1 for x, _ in leaf) == 4
        if not answer:
            expected = {p ^ (255*f) ^ (12*j) ^ (48*z)
                        for p, f, j in product(range(0, 4, 1 << z),
                                               range(2), range(1 << z))}
            assert expected == {x for x, _ in leaf}
    sample = sum(groups.values(), [])
    distance = min((x ^ y).bit_count() for x, v in sample for y, w in sample if v != w)
    assert distance == 2
    print(f"Adaptive rule: {len(groups)} leaves, equal entropy, "
          f"label distance {distance}, all one-bit marginals fair")


def check_past_threshold():
    # A binary [6,3,3] code for the r > s example on page 5.
    basis = (0b001011, 0b010101, 0b100110)
    code = [0]
    for v in basis:
        code.extend([c ^ v for c in code])
    assert len(set(code)) == 8 and min(code[1:]) > 0
    checks = []
    for row in range(1, 64):
        if all(not parity(row & c) for c in basis) and rank2(checks + [row]) > len(checks):
            checks.append(row)
    assert len(checks) == 3
    for rows, distance in (((1, 2, 4), 1), (checks, 3)):
        fibers = defaultdict(list)
        for u, v in product(range(64), range(8)):
            fibers[v, apply(rows, u)].append((u, code[v]))
        assert len(fibers) == 64
        for leaf in fibers.values():
            assert len(leaf) == 8 and len({label for _, label in leaf}) == 1
            assert min((x ^ y).bit_count() for x, _ in leaf for y, _ in leaf
                       if x != y) == distance
    print("Beyond the rank limit: 128 fibers, minimum distances 1 and 3")


def real_rank(rows):
    # Integer row operations over Q, which gives the real rank here.
    basis = {}
    for row in rows:
        row = list(row)
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in basis:
                basis[j] = row
                break
            ref = basis[j]
            row = [ref[j] * x - row[j] * y for x, y in zip(row, ref)]
            factor = gcd(*row)
            if factor > 1:
                row = [x // factor for x in row]
    return len(basis)


def anchored_rank(points, anchor):
    # Remove duplicate rows and columns before exact elimination.
    rows = {tuple(int(x ^ y ^ anchor in points) for y in points) for x in points}
    return real_rank(set(zip(*rows)))


def check_trace():
    checked = 0
    for mask in range(1, 256):
        c = {x for x in range(8) if mask >> x & 1}
        bias = max(abs(sum((-1)**parity(v & x) for x in c)) for v in range(1, 8))
        for a in c:
            r = anchored_rank(c, a)
            assert 8 * (r + 1) * bias >= (8 - len(c)) * len(c)
            checked += 1
    print(f"Trace bound: {checked} anchored nonempty subsets of the 3-cube")


def shear(y):
    # Two four-bit rows, each ordered as pad 1, input 1, pad 2, input 2.
    for offset in (0, 4):
        pad, u, v = ((y >> (offset+j)) & 1 for j in (0, 1, 3))
        y ^= (pad ^ (u & v)) << (offset + 2)
    return y


def check_shear():
    for y in range(256):
        assert shear(shear(y)) == y
    count = 0
    for value in (0, 1):
        a = {y for y in range(256) if parity(shear(y) & 0x44) == value}
        b = {shear(y) for y in a}
        assert len(a) == len(b) == 128
        # The input rank is invariant under invertible affine maps because
        # phi(x+y+a) = phi(x)+phi(y)+phi(a) for every such map.
        for anchor in a:
            assert anchored_rank(a, anchor) == 16
            assert anchored_rank(b, shear(anchor)) == 1
            count += 1
    print(f"Quadratic change: {count} anchors, exact real rank 16 to 1")

def walsh_cost(permutation):
    size = len(permutation)
    assert sorted(permutation) == list(range(size))
    best = 0
    for v in range(1, size):
        coefficients = [(-1)**parity(v & x) for x in permutation]
        step = 1
        while step < size:
            for start in range(0, size, 2 * step):
                for i in range(start, start + step):
                    x, y = coefficients[i], coefficients[i + step]
                    coefficients[i], coefficients[i + step] = x + y, x - y
            step *= 2
        best = max(best, sum(map(abs, coefficients)))
    return Fraction(best, size)


def check_tradeoffs():
    # Input masks have x in the low m bits, y above x and z at the top.
    anchors = 0
    for m in (1, 2, 3):
        size = 1 << (2*m + 1)
        zbit = 1 << (2*m)
        products = [word & (word >> m) & ((1 << m) - 1) for word in range(size)]
        graph = [word for word in range(size) if bool(word & zbit) == parity(products[word])]
        for j in range(m + 1):
            mask = (1 << j) - 1
            perm = [w ^ (parity(products[w] & mask) * zbit) for w in range(size)]
            assert walsh_cost(perm) == 1 << j
            # The chosen order places the j pairs before z. No other bit moves.
            marks = {(w & mask, (w >> m) & mask) for w in range(size) if w != perm[w]}
            assert len(marks) == (4**j - 2**j) // 2
            image = {perm[w] for w in graph}
            for a in image:
                assert anchored_rank(image, a) == 4**(m-j)
                anchors += 1
    print(f"Inner product: 9 partial changes, {anchors} anchors, "
          "exact Walsh costs, marked prefixes and ranks")


def check_truncation():
    # Every triangular map in the fixed order on three bits.
    count = 0
    for rules in product(range(2), range(4), range(16)):
        marks = [(i, u) for i in range(3) for u in range(1 << i)
                 if rules[i] >> u & 1]
        deepest = [(i, u) for i, u in marks
                   if not any(j > i and v % (1 << i) == u for j, v in marks)]
        perm = [x ^ sum(1 << i for i, u in marks if x % (1 << i) == u)
                for x in range(8)]
        assert walsh_cost(perm) <= 1 + 6 * len(deepest)
        for p in range(4):
            cut = [x ^ ((perm[x] ^ x) & ((1 << p)-1)) for x in range(8)]
            assert walsh_cost(cut)**2 <= 1 << p
            assert sum(a != b for a, b in zip(perm, cut)) <= len(deepest) << (3-p)
            count += 1
    print(f"Prefix truncation: {count} map and cutoff pairs")


# A term is (variable mask, satisfying values). All variables in
# a term are distinct. Complementing a DNF handles CNFs as well.
GATES = (
    ((3, 1), (12, 12), (18, 2)),
    ((5, 0), (10, 8), (17, 16)),
    ((24, 16), (6, 6), (9, 0)),
)
VARIABLES = 31


def units(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def subsets(mask):
    choice = mask
    while choice:
        yield choice
        choice = (choice - 1) & mask
    yield 0


@cache
def value(gate, word):
    return any(word & mask == target for mask, target in gate)


@cache
def unfinished(gates, free, fixed):
    return tuple(i for i, gate in enumerate(gates)
                 if any(value(gate, fixed | extra) != value(gate, fixed)
                        for extra in subsets(free)))


@cache
def depth(gates, threshold, free, fixed):
    if len(unfinished(gates, free, fixed)) < threshold:
        return 0
    return 1 + min(max(depth(gates, threshold, free ^ bit, fixed | ans)
                       for ans in (0, bit)) for bit in units(free))


def follow(gates, threshold, free, fixed, indices):
    """Make and decode a witness, including distinct actual and filled bits."""
    start = free, fixed
    filled = fixed
    records = []
    cost = 0
    for i in indices:
        if i not in unfinished(gates, free, fixed):
            return False
        mask, target = next((mask, tgt) for mask, tgt in gates[i]
                            if ((fixed ^ tgt) & mask & ~free) == 0)
        live = mask & free
        assert live
        remaining = free ^ live
        actual = max(subsets(live),
                     key=lambda a: depth(gates, threshold, remaining, fixed | a))
        assert depth(gates, threshold, remaining, fixed | actual) >= (
            depth(gates, threshold, free, fixed) - live.bit_count())
        records.append([(j, bool(actual & bit)) for j, bit in enumerate(units(mask))
                        if bit & live])
        filled |= live & target
        free, fixed = remaining, fixed | actual
        cost += live.bit_count()
        if cost >= len(indices):
            break
    assert cost >= len(indices)
    recovered = 0
    for i, record in zip(indices, records):
        term = next(mask for mask, target in gates[i]
                    if not (free & mask) and filled & mask == target)
        positions = list(units(term))
        for j, bit_value in record:
            bit = positions[j]
            assert not (bit & (free | recovered))
            recovered |= bit
            filled = (filled & ~bit) | (bit * bit_value)
    assert (free | recovered, filled & ~recovered) == start
    return True


def check_restrictions():
    witnesses = 0
    masks = 0
    for gates, threshold in ((GATES[:1], 1), (GATES, 2)):
        eta = Fraction(threshold, len(gates))
        p = eta / 128  # Width 2.
        masses = Counter()
        for free in subsets(VARIABLES):
            for fixed in subsets(VARIABLES ^ free):
                masks += 1
                h = depth(gates, threshold, free, fixed)
                masses[h] += p**free.bit_count() * ((1-p)/2)**(5-free.bit_count())
                for j in range(1, h+1):
                    count = sum(follow(gates, threshold, free, fixed, choices)
                                for choices in product(range(len(gates)), repeat=j))
                    assert count >= threshold**j
                    witnesses += count
        assert sum(masses.values()) == 1
        for j in range(1, 6):
            tail = sum(mass for h, mass in masses.items() if h >= j)
            ratio = 16*p/(1-p)
            assert tail <= (ratio/eta)**j / (1-ratio) <= Fraction(2, 4**j)
    print(f"Restriction estimate: {masks} cases, {witnesses} decoded paths")


if __name__ == "__main__":
    check_all_releases()
    check_two_rules()
    check_adaptive()
    check_past_threshold()
    check_trace()
    check_shear()
    check_restrictions()
    check_tradeoffs()
    check_truncation()
