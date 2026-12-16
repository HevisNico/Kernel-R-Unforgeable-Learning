"""Exact finite checks for Finding overloaded faces in the walk decoder.

Run with Python 3.10+ and assertions enabled. Parameters are deliberately
small. The tests exercise the arguments, not K's asymptotic constants.
"""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, isqrt

from check_prefix import move


@cache
def allowed(k, blocks, count):
    # Compute ceil(sqrt(k) / blocks**(1/5)) without floating point.
    delta = next(d for d in range(k + 1) if d**10 * blocks**2 >= k**5)
    return 2 * abs(blocks * count - k) <= blocks * delta


def passes(labels, levels):
    finest = max(levels)
    for blocks in levels:
        counts = Counter(y * blocks // finest for y in labels)
        if any(not allowed(len(labels), blocks, counts[j]) for j in range(blocks)):
            return False
    return True


def failing_count(labels, k, levels, state):
    """Count failures for a partial face. Use 1 for in, -1 for out, 0 for free."""
    required = state.count(1)
    if not required <= k <= required + state.count(0):
        return 0
    total = comb(state.count(0), k - required)
    size = max(levels)
    nodes = []
    for y in range(size):
        local = [s for lab, s in zip(labels, state) if lab == y]
        i, r = local.count(1), local.count(0)
        nodes.append([comb(r, d - i) if i <= d <= i + r else 0
                      for d in range(k + 1)])
    while True:
        if size in levels:
            for d in range(k + 1):
                if not allowed(k, size, d):
                    for row in nodes:
                        row[d] = 0
        if size == 1:
            return total - nodes[0][k]
        nodes = [[sum(a[i] * b[d-i] for i in range(d + 1)) for d in range(k + 1)]
                 for a, b in zip(nodes[::2], nodes[1::2])]
        size //= 2


def check_counts():
    n, k = 8, 4
    seeds = [tuple(range(n)), (0, 0, 0, 1, 1, 2, 4, 7), (0,) * n,
             (0, 2, 4, 6, 1, 3, 5, 7)]
    weights = (1, 4, 2, 3)
    cases = witnesses = 0
    for levels in [(2, 4, 8), (2, 8)]:
        faces = list(combinations(range(n), k))
        failures = {s: [face for face in faces
                        if not passes([s[j] for j in face], levels)] for s in seeds}
        for state in product((-1, 0, 1), repeat=n):
            inside = {i for i in range(n) if state[i] == 1}
            outside = {i for i in range(n) if state[i] == -1}
            for s in seeds:
                brute = sum(inside.issubset(f) and outside.isdisjoint(f)
                            for f in failures[s])
                assert failing_count(s, k, levels, state) == brute
                cases += 1

        def excess(state, threshold):
            need = k - state.count(1)
            if not 0 <= need <= state.count(0):
                return 0
            return sum(w * failing_count(s, k, levels, state)
                       for s, w in zip(seeds, weights)) - threshold * comb(state.count(0), need)

        for threshold in range(sum(weights) + 1):
            state = (0,) * n
            if excess(state, threshold) <= 0:
                continue
            for i in range(n):
                children = [state[:i] + (bit,) + state[i+1:] for bit in (1, -1)]
                assert sum(excess(c, threshold) for c in children) == excess(state, threshold)
                state = next(c for c in children if excess(c, threshold) > 0)
            face = tuple(i for i, s in enumerate(state) if s == 1)
            assert len(face) == k
            assert sum(w for s, w in zip(seeds, weights) if face in failures[s]) > threshold
            witnesses += 1
    assert witnesses
    print(f"Partial face counts checked against enumeration: {cases}")
    print(f"Strict witnesses recovered by descent: {witnesses}")


def mul(a, b, poly):
    result = 0
    size = 1 << (poly.bit_length() - 1)
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a >= size:
            a ^= poly
    return result


def trace(a, poly):
    result = 0
    for _ in range(poly.bit_length() - 1):
        result ^= a
        a = mul(a, a, poly)
    assert result in (0, 1)
    return result


def check_characters():
    cases = 0
    for poly in (0b1011, 0b10011, 0b100101, 0b1000011):
        q = 1 << (poly.bit_length() - 1)
        cubes = [mul(x, mul(x, x, poly), poly) for x in range(q)]
        signs = [1 - 2*trace(x, poly) for x in range(q)]
        for a, b in product(range(1, q), range(q)):
            row = [signs[mul(a, y, poly) ^ mul(b, x, poly)] for x, y in enumerate(cubes)]
            assert sum(row)**2 <= 4*q
            assert sum(row[:q//2])**2 <= 4*q
            cases += 1
    print(f"Cubic character sums on fields and hyperplanes: {cases}")


def check_rounding():
    # On GF(2^19) the cube map permutes field elements. Three independent
    # bits therefore have equal pattern counts. Aggregate identical rows.
    d, t, k = 19, 3, 125333
    assert (2**d-1) % 3
    patterns = list(product((-1, 1), repeat=t))
    m = isqrt(16*t*d - 1) + 1
    sigma = (1, -1, 1)
    scores = [sum(a*b for a, b in zip(row, sigma)) for row in patterns]
    assert sum(scores) == 0 and max(map(abs, scores)) <= m
    masses = [F(k, 2**t) * (1 + F(s, 4*m)) for s in scores]
    assert sum(masses) == k and all(0 <= p <= 2**(d-t) for p in masses)
    sizes = [int(p) for p in masses]
    for i in sorted(range(len(masses)), key=lambda j: sizes[j] - masses[j])[:k-sum(sizes)]:
        sizes[i] += 1
    assert sum(sizes) == k and max(sizes) <= 2**(d-t)
    imbalances = []
    for i in range(t):
        before = sum(p * row[i] for p, row in zip(masses, patterns))
        after = sum(c * row[i] for c, row in zip(sizes, patterns))
        assert before == sigma[i] * F(k, 4*m)
        assert abs(after - before) <= 2*m
        assert after**2 > 4*k and not allowed(k, 2, (k + after)//2)
        imbalances.append(abs(after))
    print(f"Simultaneous absolute imbalances on a {k}-set: {imbalances}")


def check_missed_witness():
    # A finite analogue of the subspace example. All nonzero masks
    # annihilating the same three-dimensional subspace are balanced.
    n, k = 64, 8
    masks = range(8, n, 8)
    common = [x for x in range(n) if all((x & a).bit_count() % 2 == 0 for a in masks)]
    assert len(common) == k and not allowed(k, 2, k)
    for a in masks:
        assert sum((x & a).bit_count() % 2 for x in range(n)) == n//2
    mean = F(sum(comb(n//2, i) * comb(n//2, k-i)
                 for i in range(k+1) if not allowed(k, 2, i)), comb(n, k))
    assert mean < F(1, 2)
    print(f"Balanced masks: mean {mean}, common face load 1")


def compositions(n, length):
    if length == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for rest in compositions(n-i, length-1):
                yield (i, *rest)


def iid_count(weights, k, levels):
    """Count passing ordered throws by merging subtrees with binomial weights."""
    nodes = [[w**r for r in range(k + 1)] for w in weights]
    while True:
        if len(nodes) in levels:
            for r in range(k + 1):
                if not allowed(k, len(nodes), r):
                    for row in nodes:
                        row[r] = 0
        if len(nodes) == 1:
            return nodes[0][k]
        nodes = [[sum(comb(r, i) * a[i] * b[r-i] for i in range(r + 1))
                  for r in range(k + 1)]
                 for a, b in zip(nodes[::2], nodes[1::2])]


def check_splits():
    cases = 0
    for levels in [(2, 4), (2, 4, 8)]:
        blocks = max(levels)
        for k in range(3, 9):
            uniform = iid_count([1]*blocks, k, levels)
            for weights in compositions(blocks, blocks):
                value = iid_count(weights, k, levels)
                assert value <= uniform
                cases += 1
                if k == blocks == 4:
                    pool = [i for i, w in enumerate(weights) for _ in range(w)]
                    assert value == sum(passes(x, levels) for x in product(pool, repeat=k))
    print(f"IID leaf laws and lengths compared to uniform: {cases}")


def evaluate(coeffs, x, poly):
    y = 0
    for a in coeffs:
        y = mul(x, y, poly) ^ a
    return y


def check_sampler():
    # Use the four distinct coordinates in GF(4) and every cubic seed.
    # The two bucket offsets are fixed throughout.
    poly = 0b111
    seeds = list(product(range(4), repeat=4))
    offsets = (seeds[86], seeds[167])

    def shifted(seed, x):
        return evaluate(seed, x, poly) ^ evaluate(offsets[x//2], x, poly)

    tuples = {tuple(shifted(seed, x) for x in range(4)) for seed in seeds}
    assert len(tuples) == 4**4
    # Other orders just permute the tuple.
    print(f"Four-point output tuples under fixed bucket shifts: {len(tuples)}")

    # A parity frequency on a retained count. Bucket multipliers take
    # values in {-1,1}. Propagate the second one by exact path counts.
    side = 16
    assert side**2 == len(seeds) and move(0, 0, side) == 0
    transitions = [[move(i, label, side) for label in range(16)] for i in range(len(seeds))]
    assert all(sorted(row[label] for row in transitions) == list(range(len(seeds)))
               for label in range(16))

    def multiplier(seed, bucket):
        hits = sum(evaluate(seed, x, poly) == 0 for x in range(2*bucket, 2*bucket+2))
        return (-1)**hits

    left = [multiplier(a, 0) for a in seeds]
    right = [multiplier(a, 1) for a in seeds]
    independent = F(sum(left)*sum(right), len(seeds)**2)
    counts, nonzero = right, 0
    for steps in range(1, 33):
        counts = [sum(counts[j] for j in row) for row in transitions]
        walked = F(sum(a*b for a, b in zip(left, counts)), len(seeds) * 16**steps)
        error = abs(walked - independent)
        assert error <= F(471, 500)**steps
        nonzero += error > 0
    assert nonzero
    print(f"Inner walk product bounds: {steps} lengths, {nonzero} nonzero errors")


def check_margins():
    cases = 0
    for i in range(65):
        for j in range(65-i):
            q, delta = F(i, 64), F(j, 64)
            z = delta/8
            assert ((1+z)*z + z*q)/16 <= z
            assert (q+delta)*(z-2*z*z) - z*(q+z) >= delta**2/16
            cases += 1
    assert 4*3 + 3 - 32//2 == -1  # smooth replacement exponent
    assert F(1, 36*5) > F(1, 200)  # discarded levels vs bracket width
    assert 32**2 // (2*16) == 32  # exponent for recompilation
    print(f"Additive moment and tail margins: {cases}")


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


@cache
def finish(d, target, i=0, r=0):
    if i == d:
        return F(r == target)
    stay = F(2**r, 2**i)
    value = stay * finish(d, target, i+1, r)
    if stay < 1:
        value += (1-stay) * finish(d, target, i+1, r+2)
    return value


def check_ranks():
    matrices = 0
    for d in range(1, 7):
        pairs = list(combinations(range(d), 2))
        histogram = Counter()
        for code in range(2**len(pairs)):
            rows = [0]*d
            for index, (i, j) in enumerate(pairs):
                bit = (code >> index) & 1
                rows[i] |= bit << j
                rows[j] |= bit << i
            histogram[rank(rows)] += 1
            matrices += 1
        for r in range(d+1):
            t = d-r
            probability = finish(d, r)
            assert probability == F(histogram[r], 2**len(pairs))
            if r % 2 == 0:
                assert probability >= F(1, 3 * 2**(t*(t-1)//2))
    print(f"Alternating matrices checked against rank recursion: {matrices}")


def check_translations():
    # Restrict the trace cubics over GF(2^7) to the first 64 elements.
    # Maximize a common score on all 127 nonzero leading coefficients.
    poly = 0b10000011
    d, target = 3, 2
    space = range(64)
    units = [1 << i for i in range(6)]
    cubes = [mul(x, mul(x, x, poly), poly) for x in space]
    phases, forms = [], []
    for a in range(1, 128):
        g = [trace(mul(a, z, poly) ^ x, poly) for x, z in enumerate(cubes)]
        rows = [sum((g[x ^ y] ^ g[x] ^ g[y] ^ g[0]) << i for i, y in enumerate(units))
                for x in space]
        assert rank(rows) >= 7-4
        phases.append(g)
        forms.append(rows)

    def state(rows, directions):
        images = [rows[x] for x in directions]
        if rank(images) != len(images):
            return None
        return rank(sum(((image & y).bit_count() % 2) << j
                        for j, y in enumerate(directions)) for image in images)

    def score(directions):
        return sum(finish(d, target, len(directions), r) for rows in forms
                   if (r := state(rows, directions)) is not None)

    chosen = []
    for i in range(d):
        values = [score(chosen + [x]) for x in space]
        loss = sum(F(2**i, 2**rank(rows)) for rows in forms)
        assert sum(values) / len(space) >= score(chosen) - loss
        chosen.append(values.index(max(values)))
    flat = [0]
    for x in chosen:
        flat += [y ^ x for y in flat]
    assert len(set(flat)) == 2**d

    survivors = Counter()
    for rows, g in zip(forms, phases):
        r = state(rows, chosen)
        if r is None:
            continue
        sums = [sum(1-2*g[y ^ x] for x in flat) for y in space]
        assert all(z*z in (0, 2**(2*d-r)) for z in sums)
        assert sum(z != 0 for z in sums) * 2**(d-r) == len(space)
        survivors[r] += 1
    assert survivors[target] == score(chosen) > 0
    print(f"Greedy directions in a binary hyperplane: {chosen}")
    print(f"Shift spectra checked: {sum(survivors.values())}, target rank: {survivors[target]}")


def check_potential():
    # Irregular coordinate sets inside GF(2^7). Track the penalized
    # correlation and check the conditional estimates for every extension.
    poly = 0b10000011
    q, d, target = 128, 3, 2
    field = range(q)
    units = [1 << i for i in range(7)]
    cubes = [mul(x, mul(x, x, poly), poly) for x in field]
    penalty = F(1, 16)
    checks = 0
    for coords in [set(range(91)), {x for x in field if (x*x+2*x) % 19 > 4}]:
        assert len(coords) > q//2
        forms = []
        for a in range(1, 9):
            g = [trace(mul(a, z, poly) ^ x, poly) for x, z in enumerate(cubes)]
            rows = [sum((g[x ^ y] ^ g[x] ^ g[y] ^ g[0]) << i for i, y in enumerate(units))
                    for x in field]
            f = [1-2*v for v in g]
            b = [v if i in coords else 0 for i, v in enumerate(f)]
            forms.append((rows, f, b))

        def multiplier(rows, directions, provisional=False):
            images = [rows[x] for x in directions]
            if not provisional and rank(images) != len(images):
                return F(0)
            r = rank(sum(((image & y).bit_count() % 2) << j
                         for j, y in enumerate(directions)) for image in images)
            return finish(d, target, len(directions), r)

        chosen, flat = [], [0]
        for i in range(d):
            m = len(flat)
            values = [F(0)]*q
            for rows, f, b in forms:
                p = multiplier(rows, chosen)
                full = [sum(f[x ^ u] for u in flat) for x in field]
                part = [sum(b[x ^ u] for u in flat) for x in field]
                corr = F(sum(b[x]*full[x] for x in field), q)
                assert corr == F(sum(a*b0 for a, b0 in zip(part, full)), m*q)
                energy = F(sum(g*g for g in part), m*q)
                prob_sum = energy_sum = increment = F(0)
                for z in field:
                    trial = chosen + [z]
                    real = multiplier(rows, trial)
                    temp = multiplier(rows, trial, provisional=True)
                    extra = F(sum(b[x]*full[x ^ z] for x in field), q)
                    square = F(sum((part[x]+part[x ^ z])**2 for x in field), 2*m*q)
                    values[z] += real*(corr + extra - F(1, 4)) - penalty*square
                    prob_sum += temp
                    increment += temp*extra
                    energy_sum += square
                    checks += 1
                if rank(rows[x] for x in chosen) == i:
                    assert prob_sum == p*q
                    assert (increment/q)**2 <= F(16*m*m, q)
                assert energy_sum/q == energy + m*F(sum(b), q)**2
            assert max(values) > 0
            z = values.index(max(values))
            assert z not in flat
            chosen.append(z)
            flat += [x ^ z for x in flat]
    print(f"Penalized correlation and energy extensions: {checks}")


def check_list():
    # Uniformly random k-sets give the same failure probability at
    # every balanced binary mask. Use this as a finite search guarantee.
    n, k = 16, 4
    seeds = [[(x & a).bit_count() % 2 for x in range(n)] for a in range(1, n)]
    faces = list(combinations(range(n), k))
    rows = [tuple(i for i, s in enumerate(seeds)
                  if not allowed(k, 2, sum(s[x] for x in face))) for face in faces]
    rows = sorted(set(rows))
    gamma = F(2*comb(n//2, k), comb(n, k))
    rounds = (8*(len(seeds)-1).bit_length()) // gamma
    weights = [2**rounds for _ in seeds]
    hits = [0]*len(seeds)
    for _ in range(rounds):
        row = max(rows, key=lambda a: sum(weights[i] for i in a))
        assert sum(weights[i] for i in row) >= gamma * sum(weights)
        for i in row:
            weights[i] //= 2
            hits[i] += 1
    assert min(hits) >= gamma * rounds / 2
    print(f"One list for all {len(seeds)} seeds: {rounds} faces, minimum hits {min(hits)}")


if __name__ == "__main__":
    check_counts()
    check_characters()
    check_rounding()
    check_missed_witness()
    check_splits()
    check_sampler()
    check_margins()
    check_ranks()
    check_translations()
    check_potential()
    check_list()
