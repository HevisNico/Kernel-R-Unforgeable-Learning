"""Finite checks for Avoiding consensus in shifted tables.

Use Python 3.10+ with assertions enabled. All arithmetic in the tests is
exact. Each test checks the hypotheses it uses, which may be weaker than
the full promise of the reduction. Small examples do not test asymptotics.
"""
from functools import reduce
from itertools import combinations, product
from math import comb
from operator import xor
from random import Random


def mul(x, y):
    """Multiply in GF(32) modulo X^5 + X^2 + 1."""
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x & 32:
            x ^= 37
        y >>= 1
    return z


F = range(32)
MUL = [[mul(a, b) for b in F] for a in F]
INV = {x: next(y for y in F if MUL[x][y] == 1) for x in range(1, 32)}


def lagrange(points, x):
    coeffs = []
    for a in points:
        w = 1
        for b in points:
            if b != a:
                w = MUL[w][MUL[x ^ b][INV[a ^ b]]]
        coeffs.append(w)
    return coeffs


def interpolate(bits):
    # Interpolate the four bits by a polynomial of degree at most three.
    return tuple(reduce(xor, (v for i, v in enumerate(lagrange(range(4), x))
                              if bits >> i & 1), 0) for x in F)


CODE = tuple(interpolate(t) for t in range(16))
assert all(sum(a == b for a, b in zip(f, g)) <= 3 for f, g in combinations(CODE, 2))


def lin(columns, word):
    return reduce(xor, (a for i, a in enumerate(columns) if word >> i & 1), 0)


def rank(columns):
    pivots = {}
    for value in columns:
        while value:
            j = value.bit_length()
            if j not in pivots:
                pivots[j] = value
                break
            value ^= pivots[j]
    return len(pivots)


def greedy(b):
    """Choose J one column at a time on the first five coordinates."""
    available = {a: [] for a in range(1, 32)}
    j = []
    for i, image in enumerate(b[:5]):
        def extend(c):
            choices = {}
            for a, cols in available.items():
                tmp = cols + [image ^ MUL[a][c]]
                if rank(tmp) == i+1:
                    choices[a] = tmp
            return choices
        c, updated = max(((c, extend(c)) for c in F), key=lambda p: len(p[1]))
        assert 32*len(updated) >= (32-2**i)*len(available)
        available = updated
        j.append(c)
    assert len(available) >= 8
    return j+[0], list(available)[:8]


def compile_lookup(b, a, offset):
    """Look up b*x XOR a*u XOR offset with six index bits and three seed bits."""
    j, points = greedy(b)
    weights = lagrange(points, 0)
    assert all(weights)
    # Two zero-constant quadratic polynomials use four independent field
    # elements. The first three seed bits are the original input u.
    tables = [[] for _ in CODE]
    shifts = []
    for point, weight in zip(points, weights):
        p2 = MUL[point][point]
        def linear_index(x):
            return (lin(b, x) ^ MUL[point][lin(j, x)]) | (x & 32)
        inv = {linear_index(x): x for x in range(64)}
        assert len(inv) == 64
        def random_part(seed):
            u = seed & 7
            z1, z2, c1, c2 = ((seed >> (3+5*i)) & 31 for i in range(4))
            z = lin(a, u) ^ MUL[point][z1] ^ MUL[p2][z2]
            mask = MUL[weight][MUL[point][c1] ^ MUL[p2][c2]] & 1
            return z | (mask << 5)
        shift = [inv[random_part(1 << i)] for i in range(23)]
        assert rank(shift) == 6
        shifts.append(shift)
        for t, poly in enumerate(CODE):
            table = []
            for x in range(64):
                addr = linear_index(x)
                bit = MUL[weight][poly[(addr & 31) ^ offset]] & 1
                table.append(bit ^ (addr >> 5))
            assert sum(table) == 32
            tables[t].append(table)
    for u, v in combinations(shifts, 2):
        assert rank([a | (b << 6) for a, b in zip(u, v)]) == 12
    return shifts, tables


def test_compiler():
    rng = Random(260103)
    count = 0
    maps = [([0]*6, [1, 2, 0], 1), ([0, 0, 0, 0, 0, 3], [0, 0, 0], 0),
            ([1, 2, 3, 0, 2, 1], [1, 0, 3], 2)]
    maps += [([rng.randrange(4) for _ in range(6)],
              [rng.randrange(4) for _ in range(3)], rng.randrange(4)) for i in range(5)]
    for b, a, offset in maps:
        shifts, tables = compile_lookup(b, a, offset)
        for mask in [0, (1 << 20)-1] + [rng.getrandbits(20) for _ in range(14)]:
            for u in range(8):
                disp = [lin(s, u | (mask << 3)) for s in shifts]
                for x in range(64):
                    secret = lin(b, x) ^ lin(a, u) ^ offset
                    for t, batch in enumerate(tables):
                        result = reduce(xor, (tab[x ^ d] for tab, d in zip(batch, disp)), 0)
                        assert result == (t >> secret & 1)
                        count += 1
    print(f"Verified {count:,} lookup identities and {len(maps)*28} joint ranks.")


def test_prefix():
    # Condition on one independent point of the first slice and try all
    # second blocks. Decode within the 16-word code. Each nonzero direction
    # covers every point except the target. Count direction zero as failure.
    rng = Random(103)
    def noisy(t, errors):
        vals = list(CODE[t])
        for pos in rng.sample(list(F), errors):
            vals[pos] ^= rng.randrange(1, 32)
        return tuple(vals)
    def agreement(a, b):
        return sum(x == y for x, y in zip(a, b))
    total = stable = valid = 0
    for target in range(16):
        law = [(noisy(target, i % 4), noisy(target ^ 7, int(i % 5 == 0)))
               for i in range(60)]
        law += [(noisy(target ^ 3, 0), noisy(rng.randrange(16), 10))
                for i in range(2)]
        law += [(noisy(target ^ 5, 0), noisy(target ^ 7, 0))]*2
        for first in CODE:
            weights = [agreement(a, first) for a, b in law]
            denom = sum(weights)
            if denom == 0:
                continue
            for second in CODE:
                counts = [agreement(b, second) for a, b in law]
                score = sum(c*w for c, w in zip(counts, weights))
                total += 1
                if 100*score < 99*32*denom:
                    continue
                stable += 1
                covered = 0
                for (_, b), w, c in zip(law, weights, counts):
                    if c < 30:
                        continue
                    covered += w
                    for x in range(4):
                        good = [f for f in CODE if sum(b[z] != f[z]
                                for z in F if z != x) <= 7]
                        assert good == [second]
                        valid += 1
                assert 100*covered >= 84*denom
                assert 3*31*covered > 2*32*denom
    assert stable > 0
    print(f"Checked {total:,} prefix transitions, {stable} stable, and {valid:,} corrections.")


def test_threshold():
    # The three shifts u, v, u XOR v are pairwise independent.
    # Generate all distinct threshold functions with these small weights.
    gset = set()
    for weights in product(range(-2, 3), repeat=3):
        for c in range(-7, 8):
            gset.add(tuple(int(sum(w*(2*(x >> j & 1)-1)
                              for j, w in enumerate(weights)) >= c) for x in range(8)))
    rng = Random(701)
    patterns = []
    for _ in range(40):
        A, B, C = [rng.sample([0, 1]*4, 8) for j in range(3)]
        patterns.append([[A[x ^ u] + 2*B[x ^ v] + 4*C[x ^ u ^ v]
                          for u, v in product(range(8), repeat=2)] for x in range(8)])
    count = 0
    # Every nonconstant word contains an oppositely labelled pair.
    # Check both orientations of each pair.
    for pattern in patterns:
        for x, y in combinations(range(8), 2):
            for g in gset:
                pairs = [(g[a], g[b]) for a, b in zip(pattern[x], pattern[y])]
                for required in [(0, 1), (1, 0)]:
                    mismatch = sum(pair != required for pair in pairs)
                    assert 2*sum(comb(3, j) for j in range(2))*mismatch >= 64
                    count += 1
    for u, v, x in product(range(8), repeat=3):
        assert (((x ^ u) & 1) ^ ((x ^ v) & 1) ^ ((x ^ u ^ v) & 1)) == (x & 1)
    print(f"Checked {count:,} bounds for {len(gset)} threshold functions and the XOR example.")


def kernel_basis(columns):
    pivots, basis = {}, []
    for i, col in enumerate(columns):
        witness = 1 << i
        while col:
            k = col.bit_length()
            if k not in pivots:
                pivots[k] = col, witness
                break
            v, w = pivots[k]
            col ^= v
            witness ^= w
        if not col:
            basis.append(witness)
    return basis


def walsh(values):
    out = list(values)
    step = 1
    while step < len(out):
        for j in range(0, len(out), 2*step):
            for i in range(j, j+step):
                a, b = out[i], out[i+step]
                out[i], out[i+step] = a+b, a-b
        step *= 2
    return out


def choose_parity(groups):
    """Choose a nonzero frequency of minimum energy without the vote function.

    groups[i][j] contains a balanced bit table and the rows of its shift
    matrix as integer masks. Return the frequency, energy numerator and
    denominator, and scaled coefficients. Runtime is exponential in the
    largest kernel dimension. A large minimum energy is inconclusive.
    """
    from collections import defaultdict
    N = len(groups[0][0][0])
    n, b = N.bit_length()-1, len(groups[0])
    assert N >= 2 and 2**n == N
    denom = len(groups)*N**b
    coefs = [defaultdict(int) for _ in range(N)]
    for group in groups:
        assert len(group) == b
        spectra, rows = [], []
        for table, matrix in group:
            assert len(table) == N and sum(table)*2 == N and len(matrix) == n
            spectra.append(walsh(1-2*v for v in table))
            rows.extend(matrix)
        basis = kernel_basis(rows)
        for z in range(1 << len(basis)):
            lam = lin(basis, z)
            a = support = 0
            scale = 1
            for j in range(b):
                v = lam & (N-1)
                lam >>= n
                a ^= v
                if v:
                    support |= 1 << j
                    scale *= spectra[j][v]
                else:
                    scale *= N
            if scale:
                coefs[a][support] += scale
    energies = [sum(v*v for v in row.values()) for row in coefs]
    chosen = min(range(1, N), key=energies.__getitem__)
    return chosen, energies[chosen], denom*denom, coefs


def visible_space(group):
    """Span of candidate index frequencies after averaging over the seed.

    Use the *linear hull* of each Walsh support to get a polynomial-size
    upper bound. Input format is the same as for choose_parity.
    """
    index, seed = [], []
    for table, matrix in group:
        spectrum = walsh(1-2*v for v in table)
        # A basis is enough even when the spectrum is dense.
        basis = []
        for v, weight in enumerate(spectrum):
            if weight and rank(basis + [v]) > len(basis):
                basis.append(v)
        index.extend(basis)
        seed.extend(lin(matrix, v) for v in basis)
    return [lin(index, v) for v in kernel_basis(seed)]


def prefix_count(space, prefix, length):
    """Number of nonzero vectors in the span with these low-order bits."""
    projection = [v & ((1 << length)-1) for v in space]
    k = rank(projection)
    if rank(projection + [prefix]) != k:
        return 0
    return (1 << (rank(space)-k)) - int(prefix == 0)


def choose_by_rank(groups):
    """Return a mask and the fraction of groups that can see it, as a ratio."""
    n = len(groups[0][0][1])
    spaces = [visible_space(group) for group in groups]
    prefix = 0
    for length in range(1, n+1):
        choices = []
        for a in (prefix, prefix | (1 << (length-1))):
            total = (1 << (n-length)) - int(a == 0)
            if total:
                cost = sum(prefix_count(v, a, length) for v in spaces)
                choices.append((a, cost, total))
        a, cost, total = choices[0]
        if len(choices) == 2:
            b, other, count = choices[1]
            if other*total < cost*count:
                a, cost = b, other
        prefix = a
    return prefix, cost, len(groups)


def test_rank_selector():
    rng = Random(100)
    checks = moments = 0
    # Tests do not need a rank promise. Vary group and table dimensions.
    for n in range(2, 6):
        N = 1 << n
        for b in (2, 3, 5, 7):
            groups = []
            for i in range(5):
                group = []
                for j in range(b):
                    v = rng.randrange(1, N)
                    tab = [(x & v).bit_count() & 1 for x in range(N)]
                    if i % 2:
                        rng.shuffle(tab)
                    mat = [rng.randrange(N) for _ in range(n)]
                    group.append((tab, mat))
                groups.append(group)
            a, cost, L = choose_by_rank(groups)
            count = 0
            initial = 0
            for group in groups:
                space = visible_space(group)
                # Independent check using the actual translation periods.
                periods = [{z for z in range(N)
                            if all(tab[x] == tab[x ^ z] for x in range(N))}
                           for tab, _ in group]
                invisible = set()
                for u in range(N):
                    masks = [sum(((row & u).bit_count() & 1) << h
                                 for h, row in enumerate(mat)) for _, mat in group]
                    invisible.update(z for z in range(N)
                                     if all((z ^ v) in p for v,p in zip(masks, periods)))
                visible = {v for v in range(1,N)
                           if all((z & v).bit_count() % 2 == 0 for z in invisible)}
                initial += len(visible)
                count += a in visible
                for k in range(n+1):
                    for low in range(1 << k):
                        direct = sum(v % (1 << k) == low for v in visible)
                        assert prefix_count(space, low, k) == direct
                        checks += 1
                hist = [0]*(1 << b)
                for u in range(N):
                    shifts = [sum(((row & u).bit_count() & 1) << h
                                  for h,row in enumerate(mat)) for _, mat in group]
                    for x in range(N):
                        word = sum(tab[x ^ v] << j
                                   for j, ((tab, _), v) in enumerate(zip(group, shifts)))
                        hist[word] += 1 - 2*((a & x).bit_count() & 1)
                if a not in visible:
                    assert not any(hist)
                    moments += 1
            assert a and count == cost and cost*(N-1) <= initial
    # A pairwise-rank example beyond 2t+1 with a nontrivial visible space.
    # The seven nonlinear tables read three bits. Use shifts z*u + z^2*v.
    group = []
    for z in range(1, 8):
        tab = [(x & 1) ^ int((x & 6) == 6) for x in F]
        mat = [sum(((MUL[t][1 << k] >> j) & 1) << (k+5*i)
                   for i, t in enumerate((z, MUL[z][z])) for k in range(5))
               for j in range(5)]
        group.append((tab, mat))
    assert all(rank(x[1]+y[1]) == 10 for x, y in combinations(group, 2))
    a, cost, _ = choose_by_rank([group])
    assert rank(visible_space(group)) == 3
    assert a == 16 and cost == 0
    print(f"Verified {checks:,} prefix counts, {moments} zero histograms "
          "and a seven-read rank certificate.")


def test_parity_choice():
    # Each group runs on the same pair of masks. This test needs rank
    # only within a group. The last instance realizes the XOR example.
    rng = Random(107)
    N, r = 8, 6
    cases = all_f = 0
    for instance in range(25):
        groups = []
        for i in range(2):
            group = []
            for rows in ([1, 2, 4], [8, 16, 32], [9, 18, 36]):
                if instance == 24:
                    table = [x & 1 for x in range(N)]
                else:
                    table = rng.sample([0, 1]*4, 8)
                    rng.shuffle(rows)
                group.append((table, rows))
            assert all(rank(a[1]+b[1]) == 6 for a, b in combinations(group, 2))
            groups.append(group)
        a, energy, denom2, coefs = choose_parity(groups)
        assert energy*(N-1) <= denom2
        if instance == 24:
            assert a != 1 and energy == 0
        # Compute the law independently by enumerating the seed.
        words = []
        for x in range(N):
            row = []
            for u in range(1 << r):
                values = []
                for group in groups:
                    outcome = 0
                    for j, (table, matrix) in enumerate(group):
                        shift = sum(((v & u).bit_count() & 1) << h
                                    for h, v in enumerate(matrix))
                        outcome |= table[x ^ shift] << j
                    values.append(outcome)
                row.append(values)
            words.append(row)
        counts = [[sum(outcome == z for vals in row for outcome in vals)
                   for z in range(8)] for row in words]
        for s in range(8):
            direct = walsh([walsh(row)[s] for row in counts])
            for freq, v in enumerate(direct):
                assert v == coefs[freq].get(s, 0)
                cases += 1
        for f in range(256):
            corr = sum((1-2*((a & x).bit_count() & 1)) *
                       sum(n*(1-2*((f >> z) & 1)) for z, n in enumerate(row))
                       for x, row in enumerate(counts))
            assert corr*corr <= energy
            all_f += 1
    # At N=128 the bound is already below the required correlation cutoff.
    N = 128
    one = [1 << i for i in range(7)]
    two = [1 << (i+7) for i in range(7)]
    groups = [[(rng.sample([0, 1]*(N//2), N), rows)
               for rows in (one, two, [x ^ y for x, y in zip(one, two)])]
              for i in range(3)]
    a, energy, den, _ = choose_parity(groups)
    assert a and 127*energy <= den and 100*energy <= den
    print(f"Checked {cases:,} coefficients and {all_f:,} correlations. "
          f"At N=128, mask {a} has energy at most 1/127.")


def affine_selector(groups):
    """Each entry consists of a nonzero linear form, bit offset and matrix rows.

    Return a nonzero frequency, energy scaled by L squared, and L squared.
    The running time is polynomial in N under the affine bound b <= 2t+1.
    """
    from collections import defaultdict
    n = len(groups[0][0][2])
    coefs = [defaultdict(int) for _ in range(1 << n)]
    for group in groups:
        projected = [lin(matrix, v) for v, c, matrix in group]
        basis = kernel_basis(projected)
        for arg in range(1 << len(basis)):
            s = lin(basis, arg)
            freq = lin([v for v, c, matrix in group], s)
            phase = lin([c for v, c, matrix in group], s)
            coefs[freq][s] += 1-2*phase
    energy = [sum(v*v for v in row.values()) for row in coefs]
    chosen = min(range(1, 1 << n), key=energy.__getitem__)
    return chosen, energy[chosen], len(groups)**2


def test_affine():
    rng = Random(2026)
    # Five tables per group with pairwise independent shifts v + a*u over GF(32).
    n, N = 5, 32
    groups = []
    for i in range(6):
        group = []
        for a in range(5):
            mat = [(1 << j) | sum(((MUL[a][1 << k] >> j) & 1) << (k+n)
                                  for k in range(n)) for j in range(n)]
            group.append((rng.randrange(1, N), rng.randrange(2), mat))
        assert all(rank(x[2]+y[2]) == 2*n for x, y in combinations(group, 2))
        groups.append(group)
    a, e, denom = affine_selector(groups)
    assert 31*e <= 5*denom
    # Check the selected energy by enumerating the law without solving a kernel.
    hist = [0]*32
    for group in groups:
        shifts = [lin(rows, v) for v, _, rows in group]
        for x in range(N):
            sign = 1-2*((a & x).bit_count() & 1)
            base = sum((((x & v).bit_count() ^ c) & 1) << j
                       for j, (v, c, _) in enumerate(group))
            for u in range(N*N):
                val = sum(((mask & u).bit_count() & 1) << j for j, mask in enumerate(shifts))
                hist[base ^ val] += sign
    assert sum(v*v for v in walsh(hist)) == e*N**6
    print("Verified affine energy on six groups of five reads.")


def quadratic_word(n):
    """Use one fixed word for all groups. Ignore the last bit when n is odd."""
    mask = ((1 << (n - n % 2))-1)//3
    return [((x & (x >> 1) & mask).bit_count() & 1) for x in range(1 << n)]


def test_quadratic():
    from fractions import Fraction
    rng = Random(412)
    cases = laws = 0
    for n in range(1, 16):
        N = 1 << n
        assert max(v*v for v in walsh(1-2*v for v in quadratic_word(n))) <= 2*N

    # The l1 norm of the signed histogram maximizes over all vote functions.
    # Evaluate it by exhaustive enumeration of the index and seed.
    for n, t, b, mod in [(3, 2, 3, 11), (4, 3, 5, 19), (3, 4, 7, 11)]:
        N = 1 << n
        def times(x, y):
            v = 0
            while y:
                if y & 1:
                    v ^= x
                y >>= 1
                x <<= 1
                if x & N:
                    x ^= mod
            return v
        # Evaluate a zero-constant degree-t polynomial at nonzero points.
        # The other field element is the free index x.
        mats = []
        for j in range(1, b+1):
            a = 1
            images = []
            for h in range(t):
                a = times(a, j)
                images.extend(times(a, 1 << k) for k in range(n))
            mats.append([sum(((z >> bit) & 1) << h for h,z in enumerate(images))
                        for bit in range(n)])
        assert all(rank(sum(ch, [])) == n*t for ch in combinations(mats, t))
        shifts = [tuple(sum(((r & u).bit_count() & 1) << h for h,r in enumerate(M))
                        for M in mats) for u in range(N**t)]
        target = quadratic_word(n)
        wy = walsh(1-2*v for v in target)
        for rep in range(4):
            group = [(rng.sample([1, 0]*(N//2), N), M) for M in mats]
            signed = [0]*(1 << b)
            for x in range(N):
                for vec in shifts:
                    z = sum(table[vec[j] ^ x] << j for j,(table, _) in enumerate(group))
                    signed[z] += 1-2*target[x]
            cases += 1
            laws += N**(t+1)
            totals = walsh(signed)
            assert sum(map(abs, signed))**2 <= sum(v*v for v in totals)
            _, _, den2, coefs = choose_parity([group])
            for s in range(1 << b):
                v = sum(wy[a]*row.get(s, 0) for a,row in enumerate(coefs))
                assert v == totals[s]*N**(b-t)
            assert sum(z*z for z in totals)*N <= 2*(1+(b-t)*(b+1)**3*(t+1))*N**(2*t+2)

    # For t=2 and shifts u,v,u+v all three frequency blocks coincide.
    # Choose N large enough for a nonvacuous quantitative guarantee.
    n, t, b = 14, 2, 3
    N = 1 << n
    assert 2*(1+(b-t)*(b+1)**3*(t+1))*25 < N
    wy = walsh(1-2*v for v in quadratic_word(n))
    w = [walsh(rng.sample([-1,1]*(N//2), N)) for _ in range(b)]
    main = sum(wy[a]*w[0][a]*w[1][a]*w[2][a] for a in range(N))
    # Only the empty and full supports can contribute.
    assert 25*(main*main+(wy[0]*N**3)**2) < N**8

    # Check the covering probabilities and distance bounds using exact
    # arithmetic on small parameters.
    parameter_checks = 0
    for t in range(1, 46):
        for b in range(t+1, 2*t+1):
            if (2*b-t)**2 > 4*b*t:
                continue
            for s in range(t+1, b+1):
                k = s-t
                outside = b-s
                threshold = (outside*k+s-1)//s
                mass = comb(s,k)*k**k*t**t
                mass *= sum(comb(outside,j)*k**j*t**(outside-j)
                            for j in range(threshold, outside+1))
                assert mass*(b+1)**3 >= s**b
                for d in range(k+threshold, k+outside+1):
                    assert 2*s-Fraction(k*k,d)-Fraction(2*t*t,b-d) <= t
                    parameter_checks += 1
    print(f"Checked {cases} quadratic-word laws, {laws:,} index-seed pairs, "
          f"and {parameter_checks:,} distance bounds. Effective at N={N}.")


def test_quadratic_limit():
    # GF(8) modulo X^3+X+1. Use the low bit for the linear functional.
    # Represent the six index bits in dual bases of the two field copies.
    def times(a,b):
        z = 0
        while b:
            if b & 1:
                z ^= a
            b >>= 1
            a <<= 1
            if a & 8:
                a ^= 11
        return z

    points = list(range(1,6))
    N, t = 64, 2
    weights = []
    balanced, exact = [], []
    for z in points:
        w = 1
        for a in points:
            if z != a:
                inv = next(v for v in range(8) if times(v, z ^ a) == 1)
                w = times(w,times(a,inv))
        weights.append(w)
        table = [times(w, times(x & 7, x >> 3)) & 1 for x in range(N)]
        assert w and sum(table) == 28
        exact.append(table)
        updated = table.copy()
        for v in [k for k in range(N) if not table[k]][:4]:
            updated[v] = 1
        assert sum(updated)==N//2
        balanced.append(updated)
    dual = [next(a for a in range(8) if all((times(1 << i, a) & 1) == (i==k)
                                           for i in range(3))) for k in range(3)]
    y = quadratic_word(6)
    for x in range(N):
        a = sum(((x >> (2*i)) & 1) << i for i in range(3))
        b = lin(dual, sum(((x >> (2*i+1)) & 1) << i for i in range(3)))
        assert (times(a,b) & 1) == y[x]

    shifts = [[times(z,a) ^ times(times(z,z),b) for z in points]
              for a,b in product(range(8),repeat=2)]
    for j,k in combinations(range(5), 2):
        assert len({(row[j],row[k]) for row in shifts}) == 64
    errors = [0]*N
    for R,S in product(shifts, repeat=2):
        offsets = [a | (b << 3) for a,b in zip(R,S)]
        for x in range(N):
            initial = updated = 0
            for j, v in enumerate(offsets):
                initial ^= exact[j][x ^ v]
                updated ^= balanced[j][x ^ v]
            assert initial == (times(x & 7, x >> 3) & 1)
            errors[x] += updated != initial
    assert max(errors)*16 <= len(points)*N**2
    # Check both union bounds at n=14, t=2 independently of the size budget.
    n, b = 14, 5
    r, L = 4*t*n, 40*t*n
    assert 8*b <= 1 << (n//2)
    assert (L*b)**t*2 < 1 << (r-n*t)
    assert n+r+1 < 3*L//5
    print(f"Verified {N**3:,} quadratic interpolations. "
          f"At most {max(errors)}/{N**2} errors per index after balancing.")


def test_transmission():
    # The two copies of P in H use a simplex code.
    n, t = 3, 7
    columns = [1 << i for i in range(n)] + list(range(1, 8))*2
    b = len(columns)
    basis = kernel_basis(columns)
    assert len(basis) == b-n
    dist = min(sum((a & c).bit_count() & 1 for c in columns) for a in range(1, 8))
    assert dist > t
    W = [sum(((v >> i) & 1) << j for j, v in enumerate(basis)) for i in range(b)]
    assert all(rank(subset) == t for subset in combinations(W, t))
    B = [1 << i for i in range(n)] + [1]*(b-n)
    # Add n-1 private seed coordinates to each shift.
    maps = []
    for i, form in enumerate(B):
        rows = [1 << (b-n+i*(n-1)+j) for j in range(n-1)]
        rows.insert(form.bit_length()-1, W[i])
        assert lin(rows, form) == W[i]
        maps.append(rows)
    checks = 0
    for x in range(1 << n):
        base = sum(((v & x).bit_count() & 1) << j for j, v in enumerate(B))
        for seed in range(1 << (b-n)):
            # The remaining seed coordinates lie in the kernels of the forms.
            assert lin(columns, base ^ lin(basis, seed)) == x
            checks += 1
    print(f"Verified {checks:,} index recoveries and {comb(b,t):,} rank tests. "
          f"Minimum distance {dist}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    test_compiler()
    test_prefix()
    test_threshold()
    test_parity_choice()
    test_rank_selector()
    test_affine()
    test_quadratic()
    test_transmission()
    test_quadratic_limit()
