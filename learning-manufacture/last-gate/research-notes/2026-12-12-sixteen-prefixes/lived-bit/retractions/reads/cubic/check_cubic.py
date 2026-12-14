"""Finite checks for the cubic time-space bound. Python 3.10+."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
from random import Random
import sys

from boolean import evaluate, field_width, power

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_reads


def bits(value, n):
    return tuple(value >> i & 1 for i in range(n))


def direct(data, a, b, w):
    # Generate every ordered coefficient by polynomial long division.
    modulus = (1 << w) + (1 << (w//2)) + 1
    acc = 0
    v = 1
    for x, y, z in product(data, repeat=3):
        if x*y*z:
            acc ^= (v & b).bit_count() & 1
        tmp = 0
        for bit in range(w):
            if a >> bit & 1:
                tmp ^= v << bit
        while tmp.bit_length() > w:
            tmp ^= modulus << (tmp.bit_length()-w-1)
        v = tmp
    return acc


def check_boolean():
    rng = Random(87)
    count = 0
    for length in (7, 8, 9, 24, 25, 72):
        w = field_width(length)
        n = length-2*w
        assert w == {7: 0, 8: 2, 9: 2, 24: 6, 25: 6, 72: 18}[length]
        for trial in range(1 << length if length < 10 else 16):
            word = bits(trial if length < 10 else rng.getrandbits(length), length)
            a = sum(x << i for i, x in enumerate(word[n:n+w]))
            b = sum(x << i for i, x in enumerate(word[n+w:]))
            expected = direct(word[:n], a, b, w) if w else 0
            assert evaluate(word) == expected
            count += 1
    for w in (2, 6, 18, 54):
        assert power(2, 3*w//2, w) == 1 and power(2, w//2, w) != 1
        assert power(2, 2**w, w) == 2
        for q in (2, 3):
            if w % q == 0:
                assert power(2, 2**(w//q), w) != 2
    # Every nonempty test of the first eight powering bits.
    w = 6
    for test in range(1, 256):
        roots = bias_sum = 0
        for a in range(1 << w):
            v = 0
            for i, bit in enumerate(bits(test, 8)):
                if bit:
                    v ^= power(a, i, w)
            roots += int(v == 0)
            bias_sum += sum((-1)**((v & b).bit_count() & 1) for b in range(1 << w))
        assert bias_sum == roots*(1 << w)
        assert roots < test.bit_length()
    print('Boolean family:', count, 'evaluations, 4 field degrees, 255 linear tests')


def rank_two(matrix, p):
    (a, b), (c, d) = matrix
    return 2 if (a*d-b*c) % p else int(any((a, b, c, d)))


def phase_norm_squared(values, p):
    counts = Counter(values)
    if p == 2:
        return (counts[0]-counts[1])**2
    a, b, c = (counts[i] for i in range(3))
    return a*a + b*b + c*c - a*b - b*c - c*a


def check_differences():
    rng = Random(87)
    for p in (2, 3):
        n = 6
        tensor = {key: rng.randrange(p) for key in product(range(n), repeat=3)}
        table = {x: sum(c*x[i]*x[j]*x[k] for (i, j, k), c in tensor.items()) % p
                 for x in product(range(p), repeat=n)}
        masks = list(product(range(p), repeat=2))
        words = list(product(range(p), repeat=4))
        trials = Counter()
        for D in combinations(range(n), 2):
            outside = sorted(set(range(n))-set(D))

            def value(y, z):
                x = [0]*n
                for i, a in zip(D+tuple(outside), z+y):
                    x[i] = a
                return table[tuple(x)]

            for z, other in permutations(masks, 2):
                diff = {y: (value(y, z)-value(y, other)) % p for y in words}
                norm = phase_norm_squared(diff.values(), p)
                for I in combinations(outside, 2):
                    J = sorted(set(outside)-set(I))

                    def coefficient(i, j):
                        return sum((z[s]-other[s])*tensor[key]
                                   for s, k in enumerate(D)
                                   for key in permutations((i, j, k))) % p

                    mat = [[coefficient(i, j) for j in J] for i in I]
                    for r, i in enumerate(I):
                        for s, j in enumerate(J):
                            def sample(u, v):
                                return diff[tuple(u*(i == k)+v*(j == k) for k in outside)]
                            observed = sample(1, 1)-sample(1, 0)-sample(0, 1)+sample(0, 0)
                            assert mat[r][s] == observed % p
                    rank = rank_two(mat, p)
                    assert norm*p**rank <= len(words)**2
                    trials[rank] += 1
        print(f'F_{p} difference matrices by rank:', [trials[i] for i in range(3)])


def check_overlap():
    n, b, m, d, a, s = 7, 1, 4, 2, 2, 2
    cube = list(product(range(2), repeat=n))
    indices = set(range(n))
    rho = F(m-b, n-b)
    pi = F(comb(n-s, b), comb(n, b))
    beta = F(1, 2)
    # Every one-bit difference of the elementary symmetric cubic has
    # a mixed coefficient of one on each pair of remaining free bits.
    def phase(x):
        return (-1)**comb(sum(x), 3)

    def red(x):
        if not x[1]:
            return 1, {1}
        return (-1)**x[3], {1, 3}

    def blue(x):
        first = 1+2*x[0]
        second = first+1 if x[first] else 5
        observed = {0, first, second}
        return (1-x[second])*(-1)**x[first], observed

    raw = sum(red(x)[0]*blue(x)[0]*phase(x) for x in cube)
    corr = F(raw, len(cube))
    recovered = F()
    variance = F()
    common_sizes = Counter()
    cells = 0
    for i in range(n):
        positions = sorted(indices-{i})
        joint = {}
        weighted = expanded = square = 0
        y_count = 2**(n-b)
        for y in product(range(2), repeat=n-b):
            samples = []
            weights = set()
            for z in (0, 1):
                x = y[:i]+(z,)+y[i:]
                r, queried = red(x)
                weights.add(F(r*n, n-len(queried)) if i not in queried else F())
                val, seen = blue(x)
                holes = set(sorted(indices-seen-{i})[:m-b]) if val else set()
                samples.append((val*phase(x), holes))
                if val:
                    assert len(holes) == m-b
            assert len(weights) == 1
            total = sum(v for v, _ in samples)
            recovered += weights.pop()*total
            square += total**2
            for mark in product(positions, repeat=d):
                weighted += sum(v for v, H in samples if set(mark) <= H)**2
            for (v, H), (w, G) in product(samples, repeat=2):
                expanded += v*w*len(H & G)**d
            pair = [y[:i]+(z,)+y[i:] for z in (0, 1)]
            seen = set.union(*(blue(x)[1] for x in pair)) - {i}
            key = tuple((j, pair[0][j]) for j in sorted(seen))
            overlap = len(samples[0][1] & samples[1][1])
            common_sizes[overlap] += 1
            joint.setdefault(key, []).append((overlap, samples[0][0]*samples[1][0]))
        assert weighted == expanded
        moment = F(square, 4*y_count)
        marked = F(weighted, 4*y_count*(n-b)**d)
        assert moment*rho**(2*d) <= marked
        assert marked <= rho**d/2 + F(a, n-b)**d + beta
        variance += moment
        for key, entries in joint.items():
            assert len(entries) == 2**(n-b-len(key))
            assert len({size for size, _ in entries}) == 1
            if entries[0][0] >= a:
                assert abs(sum(v for _, v in entries)) <= beta*len(entries)
            cells += 1
    assert corr == F(1, 8) == recovered/(n*len(cube))
    assert corr*corr <= variance/(n*pi)
    assert common_sizes[1] and any(k >= a and v for k, v in common_sizes.items())
    print('Overlap: correlation', corr, 'and', cells, 'joint leaf cylinders')
    print('  intersections by size:', sorted(common_sizes.items()))


def check_records():
    n, k, r, m = 7, 2, 4, 3
    cube = list(product(range(2), repeat=n))

    def block(x, j, state):
        i = (j+2*state) % n
        h = (i+1+2*x[i]) % n
        t = i if not x[h] else (j+4+state) % n
        return state ^ x[i] ^ x[t], {i, h, t}

    def run(x):
        states = [0]
        visits = [set() for _ in x]
        for j in range(r):
            state, seen = block(x, j, states[-1])
            states.append(state)
            for i in seen:
                visits[i].add(j)
        return tuple(states), tuple(map(frozenset, visits))

    def assign(D):
        return D | frozenset(sorted(set(range(r))-D)[:k-len(D)])

    def simulate(x, group, record, sample):
        states, visits = record
        queries = set()
        for j in sorted(group):
            state, seen = block(x, j, states[j])
            if state != states[j+1]:
                return False
            if any((i in seen) != (j in D) for i, D in zip(sample, visits)):
                return False
            queries.update(seen)
        return queries

    runs = {x: run(x) for x in cube}
    for _, visits in runs.values():
        sizes = Counter(assign(D) for D in visits if len(D) <= k)
        assert sum(sizes.values())*(k+1) >= n
        assert sum(t for t in sizes.values() if t < m) <= comb(r, k)*(m-1)

    comparisons = accepted = rejected_by_size = 0
    for sample in product(range(n), repeat=2):
        records = {x: (s, tuple(v[i] for i in sample)) for x, (s, v) in runs.items()}
        for record in set(records.values()):
            first = next((D for D in record[1] if len(D) <= k), None)
            if first is None:
                continue
            red = assign(first)
            blue = set(range(r))-red
            for x in cube:
                left = simulate(x, red, record, sample)
                right = simulate(x, blue, record, sample)
                both = left is not False and right is not False
                assert both == (records[x] == record)
                missed = sum(D <= red for D in runs[x][1])
                assert (both and n-len(right) >= m) == (records[x] == record and missed >= m)
                accepted += int(both and missed >= m)
                rejected_by_size += int(both and missed < m)
                comparisons += 1
    assert accepted and rejected_by_size
    print('Record factorization:', comparisons, 'tests,', accepted, 'accepted,',
          rejected_by_size, 'rejected by size')


def check_parameters():
    # An integer instance of the three upper bounds in overlap.md.
    # All quantities are stored as integers or as exact base-two exponents.
    k = 1 << 13
    r = 13*k*k
    M = comb(r, k)
    L = (4*k**4*M-1).bit_length()
    n = 1 << (8*L)
    m = n//(k**4*M)
    b = 1 << (2*L)  # lambda = 4
    a = 16*b
    d = b//(4*L)
    s = (4*k*k*n+r-1)//r
    assert (m-b)*(1 << L) >= n-b
    assert 3*(n-s-b+1) >= 2*(n-b+1)  # pi inverse <= (3/2)^b
    assert 3**8 < 2**13  # log2(3/2) < 5/8
    assert a*(1 << (6*L-5)) <= n-b
    # Terms after the mark normalization, before the short tree:
    for exponent in (-b+L*d, (5-4*L)*d, -2*b+2*L*d):
        assert 4*exponent <= -3*b
    assert r*(1+k*k) < b//256
    print('Parameter inequalities: k =', k, 'L =', L, 'log2(n) =', 8*L)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_boolean()
    check_differences()
    check_overlap()
    check_records()
    check_parameters()
    # The circuit returns (x0*x1)*x2. The check uses the physical supports.
    check_reads.check(3, [('*', 0, 1), ('*', 3, 2)], lambda a, b, c: a*b*c, 87)
    print('All checks passed.')
