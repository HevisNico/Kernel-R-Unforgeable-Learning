"""Finite checks for the quartic time-space bound. Standard library only."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
from random import Random
import sys

from boolean import evaluate, field_width

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_reads


def bits(x, n):
    return tuple(x >> i & 1 for i in range(n))


def direct(data, a, b, w):
    # Evaluate each surviving ordered monomial using polynomial long division.
    modulus = (1 << w) + (1 << (w//2)) + 1

    def mul(x, y):
        v = 0
        for bit in range(w):
            if y >> bit & 1:
                v ^= x << bit
        while v.bit_length() > w:
            v ^= modulus << (v.bit_length()-w-1)
        return v

    n = len(data)
    supp = [i for i in range(n) if data[i]]
    total = 0
    for i, j, s, t in product(supp, repeat=4):
        exp = ((i*n+j)*n+s)*n+t
        v = 1
        for digit in bin(exp)[2:]:
            v = mul(v, v)
            if digit == '1':
                v = mul(v, a)
        total ^= (v & b).bit_count() & 1
    return total


def check_boolean():
    rng = Random(87)
    count = 0
    for length, w in [(7, 0), (8, 2), (9, 2), (24, 6), (72, 18), (216, 54)]:
        assert field_width(length) == w
        n = length-2*w
        for trial in range(1 << length if length < 10 else 8):
            if length < 10:
                word = bits(trial, length)
            else:
                supp = set(rng.sample(range(n), 4))
                word = tuple(int(i in supp) for i in range(n)) + bits(rng.getrandbits(2*w), 2*w)
            a = sum(x << i for i, x in enumerate(word[n:n+w]))
            b = sum(x << i for i, x in enumerate(word[n+w:]))
            expected = direct(word[:n], a, b, w) if w else 0
            assert evaluate(word) == expected
            count += 1
    print('Direct ordered sums and Boolean evaluator:', count, 'words')


def norm2(count, p):
    # Squared modulus of the sum of roots of unity, with integer weights.
    if p == 2:
        return (count[0]-count[1])**2
    a, b, c = count
    return a*a + b*b + c*c - a*b - b*c - c*a


def make_table(n, p):
    rng = Random(87)
    coefficient = {t: rng.randrange(p) for t in combinations_with_replacement(range(n), 4)}
    table = {x: sum(c*x[i]*x[j]*x[s]*x[t] for (i, j, s, t), c in coefficient.items()) % p
             for x in product(range(p), repeat=n)}
    return coefficient, table


def check_differences():
    n = 7
    for p in (2, 3):
        coeff, table = make_table(n, p)
        trials = Counter()
        for i, ip, j, jp in product(range(n), repeat=4):
            if i == ip or j == jp or {i, ip} == {j, jp}:
                continue
            v = [int(l == i)-int(l == ip) for l in range(n)]
            w = [int(l == j)-int(l == jp) for l in range(n)]
            supp = sorted({i, ip, j, jp})
            free = sorted(set(range(n))-set(supp))
            r = min(2, len(free)//2)
            rows, cols = free[:r], free[r:2*r]

            def difference(y):
                x = [0]*n
                for l, value in zip(rows+cols, y):
                    x[l] = value

                def corner(u, t):
                    z = list(x)
                    z[u] = (z[u]+1) % p
                    z[t] = (z[t]+1) % p
                    return table[tuple(z)]

                return (corner(i, j)-corner(ip, j)-corner(i, jp)+corner(ip, jp)) % p

            diff = {y: difference(y) for y in product(range(p), repeat=2*r)}
            mat = []
            for u, row in enumerate(rows):
                for t, col in enumerate(cols):
                    # Include repeated direction indices, also in characteristic three.
                    expected = sum(coeff[tuple(sorted((row, col, a, b)))] *
                                   (v[a]*w[b]+v[b]*w[a])
                                   for a, b in combinations_with_replacement(supp, 2))
                    samples = sum((-1)**(x+y)*diff[tuple(x*(l == u)+y*(l == r+t)
                                  for l in range(2*r))] for x, y in product(range(2), repeat=2))
                    assert samples % p == expected % p
                    mat.append(expected % p)
            assert any((v[a]*w[b]+v[b]*w[a]) % p for a, b in combinations(supp, 2))
            rank = int(any(mat))
            if r == 2 and (mat[0]*mat[3]-mat[1]*mat[2]) % p:
                rank = 2
            counts = [list(diff.values()).count(i) for i in range(p)]
            assert norm2(counts, p)*p**rank <= len(diff)**2
            trials[r, rank] += 1
        print(f'F_{p} second differences by (side, rank):', sorted(trials.items()))


def check_cubics():
    # Compute the gradient of every affine second difference from its
    # values at zero and the coordinate vectors, including repeated indices.
    n, b = 7, 2
    sets = list(map(frozenset, combinations(range(n), b)))
    M = len(sets)
    for p in (2, 3):
        rng = Random(87)
        coeff = {t: rng.randrange(p) for t in combinations_with_replacement(range(n), 3)}

        def value(y):
            return sum(c*y[i]*y[j]*y[t] for (i, j, t), c in coeff.items()) % p

        gradient = {}
        for I, J in product(sets, repeat=2):
            z = [(int(t in I)+int(t in J)) % p for t in range(n)]
            fz = value(z)
            row = []
            for t in range(n):
                y = z.copy()
                y[t] = (y[t]+1) % p
                row.append((value(y)-fz) % p)
            gradient[I, J] = row
        total = 0
        for I, Ip in product(sets, repeat=2):
            if I == Ip:
                continue
            rows = {J: tuple((a-c) % p for a, c in zip(gradient[I, J], gradient[Ip, J]))
                    for J in sets}
            count, zeros = 0, [0]*n
            for J, Jp in product(sets, repeat=2):
                agreement = [a == c for a, c in zip(rows[J], rows[Jp])]
                for i, equal in enumerate(agreement):
                    zeros[i] += equal
                if J != Jp and (I ^ Ip) != (J ^ Jp) and 2*p*sum(agreement) >= n:
                    count += 1
            assert p*min(zeros) >= M*M
            assert 2*p*(count+2*M) >= M*M
            total += count
        print(f'F_{p} cubic: {total} nonexceptional tuples with at least n/(2p) zeros')


def check_box(p, n, b, d):
    # Check (3), (4), (5) and the exact reduction to common-set weights (7).
    # All character sums are represented by integer coefficient lists.
    m = n-2
    _, table = make_table(n, p)
    indices = set(range(n))
    subsets = list(map(frozenset, combinations(range(n), b)))
    size = len(subsets)
    eligible = comb(m, b)
    shifts = [[tuple(int(t in I)+int(t in J) for t in range(n))
               for J in subsets] for I in subsets]

    def leaves(x):
        r = 1+x[0] % 2
        t = 2+x[1] % 2
        red = 0 if x[r] == 1 and x[0] == 0 else (-1)**x[r]
        blue = 0 if x[t] == 1 and x[1] == 0 else (-1)**x[t]
        U = indices-{0, r}
        V = sum(1 << i for i in indices-{1, t}) if blue else 0
        return red, U, blue, V

    paths = {x: leaves(x) for x in table}
    marks = [sum(1 << j for j in set(mark)) for mark in product(range(n), repeat=d)]
    raw, translated, marked = ([0]*p for _ in range(3))
    gram_total, expanded = 0, [0]*p
    sizes = Counter()
    for x, fx in table.items():
        red, U, blue, V = paths[x]
        raw[fx] += red*blue
        K = {}
        for i, I in enumerate(subsets):
            for j, J in enumerate(subsets):
                y = tuple((v+t) % p for v, t in zip(x, shifts[i][j]))
                _, _, val, H = paths[y]
                K[i, j] = val, table[y], H
                if I <= U and J <= U:
                    assert paths[y][:2] == (red, U)
                    translated[table[y]] += red*val
        for W in marks:
            signed = {}
            row_sum = [0]*p
            for (i, j), (val, phase, H) in K.items():
                a = val if W & H == W else 0
                signed[i, j] = a, phase
                if subsets[i] <= U and subsets[j] <= U:
                    marked[phase] += red*a
                    row_sum[phase] += a
            gram = 0
            for i, ip in product(range(size), repeat=2):
                counts = [0]*p
                for j in range(size):
                    a, u = signed[i, j]
                    c, w = signed[ip, j]
                    counts[(u-w) % p] += a*c
                gram += norm2(counts, p)
            assert norm2(row_sum, p)**2 <= eligible**4 * gram
            gram_total += gram
        for i, ip, j, jp in product(range(size), repeat=4):
            a, fa, A = K[i, j]
            c, fc, C = K[ip, j]
            e, fe, E = K[i, jp]
            g, fg, G = K[ip, jp]
            overlap = (A & C & E & G).bit_count()
            sizes[overlap] += 1
            expanded[(fa-fc-fe+fg) % p] += a*c*e*g*overlap**d
    assert translated == [eligible**2 * v for v in raw]
    assert marked == [m**d * v for v in translated]
    assert expanded[0]-expanded[1] == gram_total
    if p == 3:
        assert expanded[1] == expanded[2]
    assert len(sizes) >= 3 and norm2(raw, p) > 0
    print(f'F_{p} box (n={n}, b={b}, d={d}):', sum(sizes.values()),
          'tuples, intersections', sorted(sizes.items()))


def check_records():
    n, k, r, m = 8, 2, 4, 2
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
    groups = [frozenset(j for j in range(r) if colour[j])
              for colour in product(range(2), repeat=r)]
    all_blocks = frozenset(range(r))
    pairs = empty = 0
    for _, visits in runs.values():
        eligible = [D for D in visits if len(D) <= k]
        assert len(eligible)*(k+1) >= n
        for D, E in product(eligible, repeat=2):
            if D & E:
                continue
            forced = Counter((R | D)-E for R in groups)
            for red in groups:
                assert forced[red] == (1 << (len(D)+len(E)) if D <= red and not E & red else 0)
            pairs += 1
            empty += int(not D or not E)
    assert 0 < empty < pairs
    print('Anchor likelihoods:', pairs, 'pairs,', empty, 'with an empty visit set')

    def force(visits, initial):
        D, E = (next((d for d in entries if len(d) <= k), None)
                for entries in (visits[:2], visits[2:]))
        if D is None or E is None or D & E:
            return None
        return (initial | D)-E

    def select(visits, _):
        for red in groups:
            hits = min(sum(not (D & g) for D in visits) for g in (red, all_blocks-red))
            if n*hits >= 2*len(visits)*m:
                return red
        return None

    for choose in (force, select):
        comparisons = accepted = rejected_by_size = failed = 0
        for trial, (i, j) in enumerate(product(range(n), repeat=2)):
            sample = (i, (j+1) % n, j, (i+j) % n)
            initial = groups[trial % len(groups)]
            records = {x: (s, tuple(v[t] for t in sample)) for x, (s, v) in runs.items()}
            for record in set(records.values()):
                red = choose(record[1], initial)
                if red is None:
                    failed += 1
                    continue
                blue = all_blocks-red
                for x in cube:
                    left = simulate(x, red, record, sample)
                    right = simulate(x, blue, record, sample)
                    both = left is not False and right is not False
                    assert both == (records[x] == record)
                    allowed = both and max(len(left), len(right)) <= n-m
                    missed = min(sum(not (D & g) for D in runs[x][1]) for g in (red, blue))
                    assert allowed == (records[x] == record and missed >= m)
                    accepted += int(allowed)
                    rejected_by_size += int(both and not allowed)
                    comparisons += 1
        assert accepted and rejected_by_size and failed
        print(choose.__name__, 'factorization:', comparisons, 'tests,', accepted, 'accepted,',
              rejected_by_size, 'rejected by size,', failed, 'failed records')


def check_parameters():
    # Powers of two give exact log(n/S). Use the ceiling of log(u+2)
    # in the subtracted term to avoid floating-point operations.
    for u, log_space in [(16384, 0), (8192, 1024), (16384, 32768)]:
        n, space = 1 << (u+log_space), 1 << log_space
        for mode, k in [('entropy', (u-100*(u+1).bit_length())//8),
                        ('width', (u+9)//10)]:
            r, H = k**8, k**2
            L = k+(k**7-1).bit_length()
            m = n//((1 << k)*k**6)
            b = n//((1 << (8*L))*L**4)
            h = 64*L*b
            assert k*n >= 2*r and (m << L) >= n
            assert 0 < 2*b <= m and 2*h+4*b <= n
            assert 256*(u+log_space) <= h and 10**8*h <= n
            # Bound the fourth power by the b-th power of a sum.
            assert F(3*16+16*(128*L+4), L**4) + F(1, 1 << (8*L-4)) <= F(1, 16)
            assert 100*(r*(space+2)+2*H*r) <= b
            assert 16*H**2*k**2*n + 8*H**2*m*(1 << k)*r < r*n//2
            if mode == 'width':
                length = b//(8*r)
                assert 2*(r*(space+2)+length*r) <= b
                assert length*m >= 100*r*n
            print(f'{mode}: u={u}, log2 S={log_space}, k={k}, floor(log2 b)={b.bit_length()-1}')


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_boolean()
    check_differences()
    check_cubics()
    check_box(2, 5, 2, 2)
    check_box(3, 5, 1, 1)
    check_records()
    check_parameters()
    circuit = [('*', 0, 1), ('*', 2, 3), ('*', 4, 5)]
    check_reads.check(4, circuit, lambda a, b, c, d: a*b*c*d, 87)
    print('All finite checks passed.')


if __name__ == '__main__':
    main()
