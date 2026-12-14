"""Finite checks for the final-answer bounds. Run with Python 3.10+."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

from address import Circuit, Layout, binary_field, multiply, probe, trit_circuit

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import check_reads


def field_product(a, b, polynomial):
    # Independent convolution with polynomial long division.
    x = 0
    for i in range(a.bit_length()):
        if a >> i & 1:
            x ^= b << i
    while x.bit_length() >= polynomial.bit_length():
        x ^= polynomial << (x.bit_length()-polynomial.bit_length())
    return x


def reference(layout, word):
    w, u, r = layout.width, layout.shift_width, layout.repetitions
    bits = iter(sum(word[i:i+r]) % 2 for i in range(0, layout.auxiliary, r))

    def read_bits(n):
        return sum(next(bits) << j for j in range(n))

    base, offset, slope = read_bits(w), read_bits(u), read_bits(u)
    matrices = [[read_bits(w) for _ in range(layout.j+1)]
                for _ in range(layout.groups)]
    assert next(bits, None) is None
    p, power = 0, 1
    for x in word[layout.auxiliary:layout.data]:
        if x == 1:
            p ^= power
        power = field_product(power, base, binary_field(w))
    mask = set(range(layout.data))
    f = g = 0
    for i in range(layout.rows):
        matrix = matrices[i*layout.groups // layout.rows]
        label = offset ^ field_product(slope, i, binary_field(u))
        for bit, row in enumerate(matrix):
            dot = sum(((row >> k) & 1)*((p >> k) & 1) for k in range(w))
            label ^= (dot % 2) << bit
        index = layout.data + i*layout.q + label % layout.q
        mask.add(index)
        f += word[index]
        g ^= int(word[index] == (label // layout.q) % 2)
    return f % 3, g, mask


def evaluate(word, gates):
    values = list(word)
    for op, i, j in gates:
        assert op in ('+', '*') and 0 <= i < len(values) and 0 <= j < len(values)
        a, b = values[i], values[j]
        values.append((a+b if op == '+' else a*b) % 3)
    return values[-1]


def check_algorithms():
    random = Random(87)
    for layout in [Layout(2, 1, 3, 2, 1), Layout(3, 2, 4, 2, 2),
                   Layout(4, 1, 5, 4, 1), Layout.family(1, 1, 2)]:
        gates = trit_circuit(layout)

        def one(word):
            f, g, mask = reference(layout, word)
            assert evaluate(word, gates) == f
            for boolean, target in enumerate((f, g)):
                probes = []

                def read(index):
                    probes.append(index)
                    return word[index]

                assert probe(layout, read, boolean) == target
                assert len(probes) == len(mask) == layout.auxiliary + 2*layout.rows
                assert set(probes) == mask
            return mask

        edges = 0
        for trial in range(100):
            x = [random.randrange(3) for _ in range(layout.n)]
            mask = one(x)
            if trial < 2:
                for i, old in enumerate(x):
                    for step in (1, 2):
                        x[i] = (old+step) % 3
                        delta = len(mask ^ one(x))
                        assert delta <= (2*layout.rows if i < layout.data else 0)
                        edges += 1
                    x[i] = old
        print(f'K={layout.rows}, q={layout.q}, N={layout.n}, gates={len(gates)}: '
              f'100 words and {edges} single-trit changes')


def check_slice():
    # Keep one control and the first table free. Set the first projection
    # to the low bit, all other parameters and remaining data to zero.
    layout = Layout(2, 1, 3, 2, 1)
    free = [layout.auxiliary, layout.data, layout.data+1]
    word = [0]*layout.n
    word[layout.width+2*layout.shift_width] = 1
    gates = trit_circuit(layout)
    # Represent constants by integers and variable wires by singleton tuples.
    c = Circuit(3)
    signals = list(word)
    for i, pos in enumerate(free):
        signals[pos] = (i,)
    for op, i, j in gates:
        left, right = signals[i], signals[j]
        if isinstance(left, tuple) and isinstance(right, tuple):
            result = (c.gate(op, left[0], right[0]),)
        elif isinstance(left, int) and isinstance(right, int):
            result = (left+right if op == '+' else left*right) % 3
        else:
            if isinstance(left, tuple):
                left, right = right, left
            assert (left, op) in ((0, '+'), (1, '*'), (0, '*'))
            result = 0 if (left, op) == (0, '*') else right
        signals.append(result)
    assert signals[-1] == (c.n+len(c.gates)-1,)

    def oracle(z, a, b):
        for i, x in zip(free, [z, a, b]):
            word[i] = x
        value = b if z == 1 else a
        assert value == evaluate(word, gates) == evaluate([z, a, b], c.gates)
        return value

    print(f'M2 slice: {len(gates)} gates before folding, {len(c.gates)} after')
    check_reads.check(3, c.gates, oracle, 87)


def check_fields():
    count = 0
    for u in (2, 3, 4):
        field = binary_field(u)
        for a, b in combinations(range(1 << u), 2):
            for width in (2, u) if u > 2 else (2,):
                mask = (1 << width)-1
                pairs = Counter(((x ^ multiply(a, y, field)) & mask,
                                 (x ^ multiply(b, y, field)) & mask)
                                for x, y in product(range(1 << u), repeat=2))
                assert len(pairs) == 1 << (2*width)
                assert set(pairs.values()) == {1 << (2*(u-width))}
                count += 1
    print('Pairwise uniform projected shifts:', count, 'row pairs and widths')
    # Evaluate all binary coefficient polynomials of length four.
    values = []
    for coeff in range(16):
        row = []
        for x in range(32):
            result = 0
            for bit in reversed(range(4)):
                result = multiply(result, x, binary_field(5)) ^ ((coeff >> bit) & 1)
            row.append(result)
        values.append(row)
    for a, b in combinations(range(16), 2):
        matches = sum(x == y for x, y in zip(values[a], values[b]))
        assert matches < (a ^ b).bit_length()
    print('Fingerprint root bound: 120 pairs over the field of order 32')


def check_hashing():
    # All linear maps on the seven nonzero three-bit inputs.
    m, q = 7, 4
    maps = [[((a & x).bit_count() & 1) + 2*((b & x).bit_count() & 1)
             for x in range(1, m+1)] for a, b in product(range(8), repeat=2)]
    for i, j in combinations(range(m), 2):
        assert q*sum(labels[i] == labels[j] for labels in maps) == len(maps)
    count = 0
    for size in range(1, m+1):
        for subset in combinations(range(m), size):
            # z scaled by m*size. Use integer arithmetic for all identities.
            z = [m*int(i in subset)-size for i in range(m)]
            assert sum(z) == 0
            squared = sum(a*a for a in z)
            total = trimmed = 0
            for labels in maps:
                buckets = Counter(labels)
                large = {b for b in buckets if q*buckets[b] > 2*m}
                assert q*sum(buckets[b] for b in large) <= sum(
                    abs(q*buckets[b]-m) for b in range(q))
                sub = Counter(labels[i] for i in subset)
                for b in range(q):
                    mass = sum(a for a, label in zip(z, labels) if label == b)
                    assert mass == m*sub[b]-size*buckets[b]
                    total += q*mass**2
                    if b not in large:
                        trimmed += q*mass**2
            assert trimmed <= total == len(maps)*(q-1)*squared
            count += 1
    print('Collision and trimmed quadratic forms:', count, 'subsets x', len(maps), 'maps')


def words(n):
    return list(product(range(3), repeat=n))


def neighbours(x):
    for i, old in enumerate(x):
        for step in (1, 2):
            yield x[:i] + ((old+step) % 3,) + x[i+1:]


def check_cylinders():
    n = 3
    cube = words(n)
    masks = [frozenset(i for i in range(n) if k >> i & 1) for k in range(1 << n)]
    phi = {y: (y[0], (y[1]+y[0]**2) % 3, (y[2]+y[1]**2) % 3) for y in cube}
    assert set(phi.values()) == set(cube)
    fixed = {}
    for y, a in product(cube, masks):
        cylinder = [phi[x] for x in cube if all(x[i] == y[i] for i in a)]
        trits = set()
        tests = set()
        for i in range(n):
            values = {x[i] for x in cylinder}
            if len(values) == 1:
                trits.add(i)
            for bit in (0, 1):
                if len({v == bit for v in values}) == 1:
                    tests.add((i, bit))
        assert len(trits) <= len(a)
        assert len(tests) <= n + len(a)
        fixed[y, a] = trits, tests
    transfers = 0
    for y, z, a, b in product(cube, cube, masks, masks):
        lost = set(b-a) | {i for i in range(n) if y[i] != z[i]}
        touched = {i for i in range(n) if i in lost or i-1 in lost}
        start, start_bits = fixed[y, a]
        end, end_bits = fixed[z, b]
        affected = (end-start) | {i for i, _ in end_bits-start_bits}
        assert affected <= touched and len(touched) <= 2*len(lost)
        transfers += 1
    print('Nonlinear change of variables:', len(fixed), 'cylinders and', transfers, 'transfers')


def check_couplings():
    n, h, threshold = 4, 3, 2
    cube = words(n)

    def mask(x, coin):
        if x[0] == 2:
            return {0, 3} | ({1} if x[3] == coin else set())
        second = 1 + (x[0]+coin) % 2
        return {0, second} | ({3} if x[second] == 1 else set())

    laws = {x: [mask(x, c) for c in (0, 1)] for x in cube}
    graph = {x: list(neighbours(x)) for x in cube}
    coupling = {}
    swapped = bad = same = optimal = 0
    for x in cube:
        for y in graph[x]:
            # Two equiprobable coins. An optimum occurs at a permutation.
            costs = [sum(len(laws[x][c] ^ laws[y][c ^ e]) for c in (0, 1))
                     for e in (0, 1)]
            flip = int(costs[1] < costs[0])
            coupling[x, y] = flip
            swapped += flip
            same += costs[0]
            optimal += costs[flip]
            bad += sum(len(laws[x][c] ^ laws[y][c ^ flip]) >= threshold for c in (0, 1))
    assert swapped > 0 and bad > 0
    m = max(len(a) for pair in laws.values() for a in pair)
    total_size = sum(len(a) for pair in laws.values() for a in pair)
    assert optimal < same <= 4*(m-1)*total_size
    degree = 2*n
    counts = Counter()
    paths = large_step = bad_paths = 0
    for x, coin, steps in product(cube, (0, 1), product(range(degree), repeat=h)):
        here, c = x, coin
        cost = big = 0
        for step in steps:
            there = graph[here][step]
            other = c ^ coupling[here, there]
            change = len(laws[here][c] ^ laws[there][other])
            big += int(change >= threshold)
            cost += change
            here, c = there, other
        assert len(laws[x][coin] ^ laws[here][c]) <= cost
        counts[here, c] += 1
        large_step += big
        bad_paths += int(big > 0)
        paths += 1
    assert len(counts) == 2*len(cube) and set(counts.values()) == {degree**h}
    assert bad_paths <= large_step == h*degree**(h-1)*bad
    print('Optimal couplings:', swapped, 'strict coin swaps,', paths, 'weighted walks')


def check_running():
    # Two rows of four data each. Column zero is the differentiated one.
    def coefficients(other, data):
        v = 0
        delta = []
        for i, z in enumerate(other):
            v ^= z % 2
            start = 4*i + 2*v
            delta.append((data[start] ^ data[start+1]) & 1)
        return delta[0] ^ delta[1], delta[1]

    trials = 0
    for other in words(2):
        for data in product(range(2), repeat=8):
            c0, c1 = coefficients(other, data)
            v, w = other[0] % 2, (other[0] ^ other[1]) & 1
            base = data[2*v] ^ data[4+2*w]
            for a, b in words(2):
                direct = data[2*v+a % 2] ^ data[4+2*w+((a ^ b) & 1)]
                assert direct == base ^ (c0*(a % 2)) ^ (c1*(b % 2))
                trials += 1
    print('Running parity:', trials, 'affine identities')
    # The ten relevant trits are two controls in the other column and
    # eight data. Average over exterior values and all hidden sets.
    n = 10
    signs = []
    for x in words(n):
        ci, ck = coefficients(x[:2], x[2:])
        signs.append(1-2*(ci ^ ck))
    for b in (1, 2):
        moments = []
        for hidden in combinations(range(n), b):
            powers = [3**i for i in hidden]
            totals = Counter()
            for code, sign in enumerate(signs):
                key = code
                for p in powers:
                    key -= (code//p % 3)*p
                totals[key] += sign
            assert len(totals) == 3**(n-b)
            moments.append(Fraction(sum(v*v for v in totals.values()), 3**(n+b)))
        c = Fraction(4, 9)*(1-Fraction(1, 81))
        mean = sum(moments)/len(moments)
        assert mean <= (1-c/n)**b
        print(f'  b={b}: coefficient second moment {mean} <= {(1-c/n)**b}')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_algorithms()
    check_fields()
    check_hashing()
    check_cylinders()
    check_couplings()
    check_running()
    check_slice()
    print('All checks passed.')
