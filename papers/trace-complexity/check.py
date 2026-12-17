"""Finite checks for 'Can traces reveal the cost of sampling?'

Run with Python 3.10+ and assertions enabled. Bit vectors are integers,
with the least significant bit as coordinate zero. No external packages.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import log2

if not __debug__:
    raise RuntimeError("Run without -O so the checks are active")


def parity(x):
    return x.bit_count() & 1


def bits(x):
    return (i for i in range(x.bit_length()) if x >> i & 1)


def combine(columns, coefficients):
    value = 0
    for j in bits(coefficients):
        value ^= columns[j]
    return value


def span(columns):
    values = {0}
    for v in columns:
        values |= {x ^ v for x in values}
    return values


def kernel_basis(columns):
    """Use the oldest possible pivot at each exchange, as in Lemma 2."""
    active, relations = [], []
    for j, v in enumerate(columns):
        for mask in range(1 << len(active)):
            relation = combine([1 << i for i in active], mask)
            if combine(columns, relation) == v:
                relations.append(relation | (1 << j))
                if relation:
                    active.remove(next(bits(relation)))
                    active.append(j)
                break
        else:
            active.append(j)
        assert len(span([columns[i] for i in active])) == 1 << len(active)
    return relations


def check_exchange():
    count = 0
    for columns in product(range(8), repeat=5):
        relations = kernel_basis(columns)
        rank = len(span(columns)).bit_length() - 1
        assert len(relations) == 5 - rank
        assert span(relations) == {x for x in range(32) if not combine(columns, x)}
        assert all(v.bit_count() <= rank + 1 for v in relations)
        for i in range(5):
            assert sum(v >> i & 1 for v in relations) <= rank + 1
        count += 1
    print(f"Kernel bases: {count} binary 3 x 5 matrices")


def check_affine():
    # The low four bits are distinct and nonzero. All six columns are even.
    rows = [i | ((i in (2, 3)) << 4) | ((i in (4, 5)) << 5)
            for i in range(2, 14)]
    assert max(r.bit_count() for r in rows) <= 3
    g = [sum(((r >> j) & 1) << i for i, r in enumerate(rows)) for j in range(6)]
    basis = g.copy()
    for i in range(1, 12):
        v = (1 << i) | 1
        if v not in span(basis):
            basis.append(v)
        if len(basis) == 10:
            break
    assert len(span(basis)) == 1024 and all(parity(v) == 0 for v in basis)
    v, w = basis[6:8], basis[8:]
    a = 0x891
    # Invert the tag by two affine functionals on the full ambient space.
    reads = []
    for j in (8, 9):
        reads.append(next(r for r in range(4096)
                          if all(parity(r & c) == (i == j)
                                 for i, c in enumerate(basis))))
    labels = {}
    projections = 0
    for z in range(4):
        t = z.bit_count()
        offset = a ^ combine(w, z)
        support = set()
        for u in range(1 << t):
            for b in span(g[:6-t]):
                x = offset ^ combine(v, u) ^ b
                assert x not in labels
                assert sum(parity(r & (x ^ a)) << j for j, r in enumerate(reads)) == z
                labels[x] = z, u
                support.add(x)
        assert len(support) == 64
        for i, j in combinations(range(12), 2):
            mask = (1 << i) | (1 << j)
            assert sorted(Counter(x & mask for x in support).values()) == [16] * 4
            projections += 1
    distance = min((x ^ y).bit_count() for x, y in combinations(labels, 2)
                   if labels[x] != labels[y])
    assert distance >= 2
    print(f"Affine laws: {len(labels)} points, {projections} pair projections, "
          f"minimum distance between distinct labels {distance}")


def check_fourier():
    # Parseval on a random translate, Eq. (8) before averaging the space.
    n = 7
    domain = range(1 << n)
    checks = 0
    for basis in ([7, 42, 75], [13, 64, 36, 7], [5, 90]):
        space = span(basis)
        dual = [v for v in domain if v and not any(parity(v & b) for b in basis)]
        for label in range(4):
            fiber = {x for x in domain if (x.bit_count() + (x & 3)) % 4 == label}
            mean = Fraction(len(fiber), len(domain))
            lhs = sum((Fraction(sum((a ^ x) in fiber for x in space), len(space))
                       - mean) ** 2 for a in domain) / len(domain)
            rhs = sum(Fraction(sum((-1) ** parity(x & v) for x in fiber),
                               len(domain)) ** 2 for v in dual)
            assert lhs == rhs
            checks += 1
    print(f"Fourier second moments: {checks} exact identities")


def decode_row(y, k):
    # One product per row. Each block contains a pad and a product input.
    return (sum(y >> (2*j) & 1 for j in range(k))
            + all(y >> (2*j+1) & 1 for j in range(k))) & 1


def check_mask():
    for k in (2, 3):
        size = 1 << (2*k)
        row = [decode_row(y, k) for y in range(size)]
        for x in (0, 1):
            fiber = [y for y in range(size) if row[y] == x]
            assert len(fiber) == size // 2
            for j in range(k):
                assert len({y & ~(3 << (2*j)) for y in fiber}) == size // 4
                assert all(row[y ^ (1 << (2*j))] == 1-x for y in fiber)
        # Exact box average over two independent copies of every block.
        total = 0
        for left, right in product(range(size), repeat=2):
            sign = 1
            for corner in range(1 << k):
                selector = sum(3 << (2*j) for j in bits(corner))
                y = left ^ ((left ^ right) & selector)
                sign *= (-1) ** row[y]
            total += sign
        bound = 1 - Fraction(2, 1 << k)
        assert Fraction(total, size**2) == bound
        # Enumerate lower-degree polynomials modulo their constant term.
        # Each truth table is stored in one integer, traversed in Gray order.
        truth = sum(v << y for y, v in enumerate(row))
        polys = [sum(int(y & m == m) << y for y in range(size))
                 for m in range(1, size) if m.bit_count() < k]
        best = abs(size - 2*truth.bit_count())
        for i in range(1, 1 << len(polys)):
            truth ^= polys[(i & -i).bit_length() - 1]
            best = max(best, abs(size - 2*truth.bit_count()))
        assert Fraction(best, size) ** (1 << k) <= bound
        assert best < size
        print(f"Mask k={k}: box average {bound}, {1 << len(polys)} polynomial "
              f"tests up to complement, max correlation {Fraction(best, size)}")

def check_two_populations():
    # A complete 16-bit example, with four rows of two blocks and L=1.
    # B_1 = <1111>, B = <1111,1100>, V = 1010, W = 0001.
    supports = [span([15, 12]), {1 ^ word for word in span([15, 10])}]
    assert supports[0].isdisjoint(supports[1])
    weights = []
    counts = [0, 0]
    for y in range(1 << 16):
        x = sum(decode_row(y >> (4*i), 2) << i for i in range(4))
        sign = int(x in supports[0]) - int(x in supports[1])
        if sign:
            z = int(sign < 0)
            counts[z] += 1
            assert parity(x) == z  # One quadratic test on the encoded bits.
        weights.append(sign)
    assert counts == [1 << 14] * 2

    # Walsh transform of the difference of the two counting measures.
    for i in range(16):
        step = 1 << i
        for start in range(0, 1 << 16, 2 * step):
            for j in range(start, start + step):
                a, b = weights[j], weights[j + step]
                weights[j], weights[j + step] = a + b, a - b
    for v, difference in enumerate(weights):
        if difference:
            # At least two rows touched in each block. This checks every
            # local view consisting of a full block plus any one other row.
            for block in (0x3333, 0xCCCC):
                assert sum(bool((v & block) & (15 << (4*j))) for j in range(4)) >= 2
    best_tv = Fraction(max(map(abs, weights)), 2 * counts[0])
    assert best_tv == Fraction(1, 8)
    print(f"Two populations: {counts[0]} words each, best one-parity TV "
          f"{best_tv}, separating quadratic TV 1")


def check_decoder():
    # A query node is (address, zero subtree, one subtree).
    common = (0, (1, 0, 1), (2, 0, (3, 1, 0)))
    forest = [common] * 3 + [(1, 0, 1), (3, (4, 1, 0), 0), (4, 1, 0)]
    m, threshold, q = 5, 3, 2
    erasure = Fraction(threshold, 2 * len(forest) * q)
    full = (1 << m) - 1
    tapes = range(1 << m)

    def follow(tree, x):
        path = []
        while isinstance(tree, tuple):
            address, zero, one = tree
            path.append(address)
            tree = one if x >> address & 1 else zero
        return path, tree

    paths = {x: [follow(tree, x)[0] for tree in forest] for x in tapes}
    label = {x: follow(common, x)[1] for x in tapes}
    short = [x for x in tapes if sum(map(len, paths[x])) <= q * len(forest)]
    assert 0 < len(short) < len(tapes) and len({label[x] for x in short}) == 2

    @cache
    def lengths(x, hidden):
        # Conditional probabilities for the additional decoding cost.
        pending = [next((i for i in path if hidden >> i & 1), None)
                   for path in paths[x]]
        pending = [i for i in pending if i is not None]
        if len(pending) < threshold:
            assert all(label[x] == label[y] for y in short
                       if not ((x ^ y) & ~hidden))
            return (Fraction(1),)
        distribution = [Fraction(0)] * (1 + hidden.bit_count())
        for address in pending:  # multiplicity counts unfinished trees
            for j, mass in enumerate(lengths(x, hidden ^ (1 << address))):
                distribution[j+1] += mass / len(pending)
        return tuple(distribution)

    entropy, expected = 0.0, Fraction(0)
    for hidden in tapes:
        weight = erasure**hidden.bit_count() * (1-erasure)**(m-hidden.bit_count())
        cells = Counter((x & (full ^ hidden), label[x]) for x in short)
        sizes = Counter(x & (full ^ hidden) for x in short)
        entropy += float(weight) * sum(
            count / len(short) * log2(sizes[view] / count)
            for (view, _), count in cells.items())
    for x in short:
        distribution = [Fraction(0)] * (m + 1)
        for hidden in tapes:
            weight = erasure**hidden.bit_count() * (1-erasure)**(m-hidden.bit_count())
            for j, mass in enumerate(lengths(x, hidden)):
                distribution[j] += weight * mass
        assert sum(distribution) == 1
        for j in range(1, m + 1):
            assert sum(distribution[j:]) <= Fraction(1, 2**j)
        expected += sum(i * p for i, p in enumerate(distribution)) / len(short)
    assert float(erasure) - log2(len(tapes) / len(short)) <= entropy + 1e-12
    assert entropy <= float(expected) + 1e-12 and expected <= 1
    print(f"Decoder: {len(short)}/{len(tapes)} short tapes, all {len(tapes)} "
          f"erasure masks per tape, mean extra reads {expected}")


def check_sgd():
    n = 4
    examples, groups, owners = {}, [], {}
    for i in range(n):
        a, b, c0, c1 = [3 << (8*i + 2*j) for j in range(4)]
        for name, marker, cross in [('A', a, (c0, c1)), ('B', b, (c1, c0))]:
            for j in (0, 1):
                examples[i, name, j] = marker | cross[j]
        for j in range(8):
            owners[8*i+j] = i
        groups.extend([(i, 'A'), (i, 'B')] * 2)
    for i in range(n-1):
        examples[i, 'E', 0] = (3 << (8*i)) | (3 << (8*i+8))
        groups.append((i, 'E'))
    masks = set(examples.values())
    assert len(masks) == len(examples) == 5*n - 1
    assert all(mask.bit_count() == 4 for mask in masks)
    assert max(sum(v >> i & 1 for v in masks) for i in owners) <= 4
    seen = {next(iter(masks))}
    while True:
        new = {v for v in masks if any(v & w for w in seen)}
        if new == seen:
            break
        seen = new
    assert seen == masks

    def execute(choices):
        order, visits = [], Counter()
        for i, name in groups:
            j = 0 if name == 'E' else choices[2*i + int(name == 'B')] ^ visits[i, name]
            visits[i, name] += 1
            order.append((i, name, j))
        assert set(order) == set(examples)
        data = [examples[e] for e in order]
        weights, flags = [0], []
        for example in data:
            update = (weights[-1] & example) == 0
            flags.append(update)
            weights.append(weights[-1] | (example if update else 0))
        gram = [[(v & w).bit_count() for v in data] for w in data]
        scores = [[(v & w).bit_count() for v in data] for w in weights]
        return (weights[-1], flags, gram, scores), order, weights

    reference = execute([0] * (2*n))[0]
    assert reference[0] == (1 << (8*n)) - 1
    assert reference[1] == [True, True, False, False] * n + [False] * (n-1)
    responses = {}
    compatible = 0
    for choices in product((0, 1), repeat=2*n):
        log, order, weights = execute(choices)
        assert (log == reference) == (choices[::2] == choices[1::2])
        if log != reference:
            continue
        compatible += 1
        y = choices[::2]

        def record(row, probe, reply):
            key = row, y[row], probe
            assert responses.setdefault(key, reply) == reply

        for time, (i, name, j) in enumerate(order):
            record(i, ('visit', time), (i, name, j))
            record(i, ('locate', name, j), time)
        for i, name in set(groups):
            record(i, ('group', name), tuple((s, j) for s, (r, g, j) in
                                             enumerate(order) if (r, g) == (i, name)))
        for address, i in owners.items():
            record(i, ('feature', address), tuple(w >> address & 1 for w in weights))
    assert compatible == 1 << n
    print(f"SGD: {len(masks)} examples, {1 << (2*n)} orders with the group "
          f"sequence, {compatible} with the full log")


if __name__ == "__main__":
    check_exchange()
    check_affine()
    check_fourier()
    check_mask()
    check_two_populations()
    check_decoder()
    check_sgd()
