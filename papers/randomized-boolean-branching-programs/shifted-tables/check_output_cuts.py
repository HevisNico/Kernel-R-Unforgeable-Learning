"""Finite checks for Sampling from the output alone. Python 3.10+, stdlib.

The product estimates are checked after raising both sides to integer
powers, using exact rational arithmetic. Word bit zero is read first.
"""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import prod


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def dot(x, y):
    return (x & y).bit_count() & 1


def insert(basis, x):
    while x:
        k = x.bit_length() - 1
        if k not in basis:
            basis[k] = x
            return True
        x ^= basis[k]
    return False


@lru_cache(maxsize=4096)
def visible(rows):
    # A triangular minor is a sequence of rows each exposing a new column.
    @lru_cache(None)
    def solve(used):
        return max((1 + solve(used | r) for r in rows if r & ~used), default=0)

    return solve(0)


def visible_direct(rows, cols):
    # Independent reference, checking ordered choices of diagonal columns.
    for k in reversed(range(1, min(len(rows), cols) + 1)):
        for chosen in permutations(range(cols), k):
            later = sum(1 << i for i in chosen)
            for i in chosen:
                if not any((row & later) == 1 << i for row in rows):
                    break
                later ^= 1 << i
            else:
                return k
    return 0


def check_visible():
    histogram = Counter()
    for rows in product(range(16), repeat=4):
        rank = visible(tuple(sorted(set(rows))))
        assert rank == visible_direct(rows, 4)
        histogram[rank] += 1
    return tuple(histogram[i] for i in range(5))


def marginals(law, t):
    return [sum((p for x, p in enumerate(law) if x >> i & 1), F(0)) for i in range(t)]


def check_product():
    t = 3
    total, sharp = 0, 0
    for q in [[F(1, 2)] * t, [F(1, 3), F(2, 5), F(3, 7)]]:
        reference = [prod(q[i] if x >> i & 1 else 1-q[i] for i in range(t))
                     for x in range(1 << t)]
        laws = []
        for mask in range(1, 256):
            law = [F(mask >> i & 1, mask.bit_count()) for i in range(8)]
            m = marginals(law, t)
            tv = sum(abs(a-b) for a, b in zip(m, q))
            ratio = prod(max(a/b, (1-a)/(1-b)) for a, b in zip(m, q))
            collision = prod(a*a/b + (1-a)**2/(1-b) for a, b in zip(m, q))
            laws.append((mask, tv, ratio, collision))
        for event in range(1, 256):
            # Conditional event probabilities from the leaves upwards.
            layers = [None] * (t+1)
            layers[-1] = [F(event >> x & 1) for x in range(8)]
            for i in reversed(range(t)):
                layers[i] = [(1-q[i])*layers[i+1][p] + q[i]*layers[i+1][p + (1 << i)]
                             for p in range(1 << i)]
            rho = sum(reference[x] for x in bits(event))
            assert layers[0][0] == rho
            bound = rho
            for i in range(t):
                gains = [max(layers[i+1][p + (a << i)] / weight
                             for p, weight in enumerate(layers[i]) if weight)
                         for a in range(2)]
                cost = (1-q[i])*gains[0] + q[i]*gains[1]
                rows = tuple(sum(1 << (x >> i) for x in bits(event)
                                 if x % (1 << i) == p) for p in range(1 << i))
                assert 1 <= cost <= visible(rows)
                bound *= cost
            for mask, tv, ratio, collision in laws:
                value = F((event & mask).bit_count(), mask.bit_count())
                assert value**t <= bound*ratio
                assert value**(2*t) <= bound*collision
                assert max(0, value-tv)**t <= bound
                total += 1
                sharp += (0 < rho < 1 and value == 1 and tv == 0 and bound == 1)
    return total, sharp


def segments():
    # Adaptive depth-three parity trees, including paths using dependent rows.
    # The first block asks two questions, the second tests a third parity.
    count = independent = disagreements = 0
    forms = range(1, 8)
    masks = {a: sum(dot(a, x) << x for x in range(8)) for a in forms}
    for first in forms:
        for second in product(forms, repeat=2):
            prefix = [0]*4
            for x in range(8):
                r = dot(first, x)
                prefix[2*r + dot(second[r], x)] |= 1 << x
            for third in product(forms, repeat=4):
                # Full partition of the eight possible transcripts.
                fresh = tuple(p.bit_count() for p in prefix for _ in range(2))
                actual = tuple(2*(p & (masks[a] if answer else ~masks[a])).bit_count()
                               for p, a in zip(prefix, third) for answer in range(2))
                assert sum(fresh) == sum(actual) == 16
                free = all(b != first and all(third[2*j+k] not in (b, first, b ^ first)
                                              for k in range(2))
                           for j, b in enumerate(second))
                if free:
                    assert actual == fresh == (2,)*8
                    independent += 1
                disagreements += actual != fresh
                count += 1
    # Reading one parity twice can accept different answers only on a restart.
    assert sum(dot(1, x) != dot(1, x) for x in range(8)) == 0
    assert sum(dot(1, x) != dot(1, y) for x, y in product(range(8), repeat=2)) == 32
    return count, independent, disagreements


@lru_cache(None)
def modulus_for(s):
    """First irreducible found by trial division, for small fields only."""
    if s < 1:
        raise ValueError("A field degree must be positive")

    def divisible(f, g):
        while f.bit_length() >= g.bit_length():
            f ^= g << (f.bit_length() - g.bit_length())
        return not f

    for f in range((1 << s) + 1, 1 << (s + 1), 2):
        if not any(divisible(f, g) for g in range(3, 1 << (s//2 + 1), 2)):
            return f
    raise AssertionError("Missing irreducible polynomial")


def field_mul(a, b, s):
    modulus = modulus_for(s)
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a >> s:
            a ^= modulus
    return result


def pack(values, s):
    return sum(x << (s*i) for i, x in enumerate(values))


def unpack(x, s, length):
    return tuple(x >> (i*s) & ((1 << s)-1) for i in range(length))


def sequence(points, amplitudes, length, s):
    out = [0]*length
    for a, v in zip(points, amplitudes, strict=True):
        for i in range(length):
            out[i] ^= v
            v = field_mul(v, a, s)
    return tuple(out)


def sample_words(n, d, s):
    """Enumerate (5) with multiplicity. Length is 2**(2*d*s).

    The field degree s controls the error. See pages 7-8 for parameters.
    The final symbol is shortened to give exactly n output bits.
    """
    if min(d, s) < 1 or n <= d*s:
        raise ValueError("Expected positive d,s and n > d*s")
    length = (n - d*s + s - 1)//s
    for seed in range(1 << (2*d*s)):
        a = unpack(seed, s, d)
        b = unpack(seed >> (s*d), s, d)
        yield pack(a + sequence(a, b, length, s), s) & ((1 << n)-1)


def first_success(test, n, d, s):
    """Use only the output. None means a list miss, subject to the promise."""
    return next((x for x in sample_words(n, d, s) if test(x)), None)


def check_list():
    # Two rare events in different quadratic coordinate systems. The search
    # sees just their joint complement. This small example tests enumeration.
    def accepts(x):
        a = x ^ ((x & 1) & (x >> 1)) << 5
        b = x ^ (((x >> 2) & (x >> 6) & 1) << 8)
        return bool((a >> 5) and ((b >> 7) ^ 3))

    words = list(sample_words(17, 2, 3))
    full, _, _ = compare_laws(3, 2, 4)
    projected = Counter()
    for x, count in full.items():
        projected[x % (1 << 17)] += count
    assert Counter(words) == projected
    hit = first_success(accepts, 17, 2, 3)
    assert hit is not None and hit != 0 and accepts(hit)
    assert first_success(lambda _: False, 17, 2, 3) is None

    # Six segments of three independent queries, with at most three states at
    # the boundaries (one absorbing failure, two possible values of x_0).
    # In each later segment ask x_i or x_i + x_0 according to the state.
    def event(x):
        mode = x & 1
        if x & 6:
            return False
        for i in range(3, 18, 3):
            form = (1 << i) | mode
            if dot(x, form) or (x >> (i+1)) & 3:
                return False
        return True

    assert sum(map(event, range(1 << 18))) == 2
    count = sum(map(event, sample_words(18, 1, 8)))
    p = F(count, 1 << 16)
    rho = F(2, 1 << 18)
    eta = F(1, 256)  # L - 1 = 1 for the last, shortened symbol
    additive = 8*eta*(1 + 5*3)
    relative = 1 + 8*eta
    base = rho*3**5
    assert max(0, p-additive)**6 <= base < (1-additive)**6
    assert p**6 <= base*relative**6 < 1
    return len(words), hit, str(p)


def transform(points, raw, s, inverse=False, last=None):
    """Choose inverse=True to generate a word from its recurrence residuals."""
    d = len(points)
    e = [1] + [0]*d
    for a in points:
        for j in reversed(range(1, d+1)):
            e[j] ^= field_mul(e[j-1], a, s)
    out = list(raw)
    for i in range(d, len(out)):
        for j in range(1, d+1):
            arg = out if inverse else raw
            out[i] ^= field_mul(e[j], arg[i-j], s)
        if i+1 == len(out) and last is not None:
            out[i] &= (1 << last)-1
    return tuple(out)


def all_maps(s, d, length, last):
    # Exhaustively invert and compute the binary degrees by finite differences.
    n = s*(d+length-1) + last
    mask = (1 << (s*d))-1
    values = []
    for x in range(1 << n):
        a = unpack(x, s, d)
        z = unpack(x >> (s*d), s, length)
        y = transform(a, z, s, last=last)
        assert transform(a, y, s, inverse=True, last=last) == z
        values.append((x & mask) | (pack(y, s) << (s*d)))
    assert len(set(values)) == 1 << n
    for i in range(n):
        for x in range(1 << n):
            if x >> i & 1:
                values[x] ^= values[x ^ (1 << i)]
    degree = max(x.bit_count() for x, y in enumerate(values) if y)
    assert degree == d+1
    return 1 << n, degree


def compare_laws(s, d, length):
    Q = 1 << s
    tuples = list(product(range(Q), repeat=d))
    samples, graph = Counter(), set()
    for a in tuples:
        for b in tuples:
            z = sequence(a, b, length, s)
            assert not any(transform(a, z, s)[d:])
            samples[pack(a+z, s)] += 1
            g = transform(a, b+(0,)*(length-d), s, inverse=True)
            graph.add(pack(a+g, s))
    assert set(samples) <= graph
    assert len(graph) == samples.total() == Q**(2*d)
    assert all(samples[x] == 1 for x in graph if len(set(unpack(x, s, d))) == d)
    distance = F(len(graph)-len(samples), len(graph))
    assert 2*distance <= F(d*(d-1), Q)
    return samples, graph, distance


def check_signs():
    # 5 bits, all quadratic signs up to a global negation.
    samples, graph, distance = compare_laws(1, 2, 3)
    terms = [v for v in range(1, 32) if v.bit_count() <= 2]
    masks = [sum(1 << x for x in range(32) if x & v == v) for v in terms]
    gmask = sum(1 << x for x in graph)
    largest_graph = largest_sample = 0
    values = 0
    for i in range(1 << len(masks)):
        if i:
            values ^= masks[(i & -i).bit_length()-1]  # Gray order
        average = F(values.bit_count(), 32)
        graph_mass = F((values & gmask).bit_count(), len(graph))
        sample_mass = F(sum(count for x, count in samples.items() if values >> x & 1),
                        samples.total())
        assert abs(sample_mass-graph_mass) <= distance
        largest_graph = max(largest_graph, 2*abs(graph_mass-average))
        largest_sample = max(largest_sample, 2*abs(sample_mass-average))
    return 1 << len(masks), str(largest_sample), str(largest_graph)


def degree_rows(n, degree, points):
    terms = sorted(sum(1 << i for i in t) for k in range(degree+1)
                   for t in combinations(range(n), k))
    basis = {}
    for x in points:
        insert(basis, sum(1 << i for i, t in enumerate(terms) if x & t == t))
        if len(basis) == len(terms):
            break
    return len(basis), len(terms)


def check_graphs():
    output = []
    for s, d, length in [(2, 1, 3), (2, 2, 4), (3, 2, 4)]:
        samples, graph, distance = compare_laws(s, d, length)
        n = s*(d+length)
        rank, dimension = degree_rows(n, d, graph)
        assert rank == dimension
        r, m = degree_rows(n, d+1, graph)
        assert r < m
        output.append((len(samples), len(graph), str(distance), rank))
    return output


def check_splits():
    # A split into complementary kernels suffices. Output bases and affine
    # translations only relabel the rows and columns. Use S=(a,b,a*b) over F4.
    _, graph, _ = compare_laws(2, 1, 2)
    subspaces = set()
    for a, b, c in combinations(range(1, 64), 3):
        vecs = (a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c)
        if 0 not in vecs:
            subspaces.add(sum(1 << i for i in vecs))
    assert len(subspaces) == 1395

    def labels(mask):
        points = (0, *bits(mask))
        cosets = {}
        result = []
        for x in sorted(graph):
            representative = min(x ^ v for v in points)
            result.append(cosets.setdefault(representative, len(cosets)))
        return result

    # Maximum identity submatrix size by recursion on rows and forbidden columns.
    def induced_matching(rows):
        @lru_cache(None)
        def search(index, forbidden, picked):
            if index == len(rows):
                return 0
            row = rows[index]
            best = search(index+1, forbidden, picked)
            if not row & picked:
                for k in bits(row & ~forbidden):
                    best = max(best, 1+search(index+1, forbidden | row, picked | (1 << k)))
            return best
        result = search(0, 0, 0)
        search.cache_clear()
        return result

    kernels = sorted(subspaces)
    codes = [labels(mask) for mask in kernels]
    # Only the multiset of row masks matters for the matching number.
    counts = Counter()
    for i, a in enumerate(kernels):
        for j in range(i):
            if a & kernels[j]:
                continue
            rows = [0]*8
            for u, v in zip(codes[i], codes[j]):
                rows[u] |= 1 << v
            assert sum(r.bit_count() for r in rows) == len(graph)
            counts[tuple(sorted(rows))] += 1
    assert counts.total() == 1395*512//2
    hist = Counter()
    for rows, count in counts.items():
        hist[induced_matching(rows)] += count
    return counts.total(), sorted(hist.items())


def monic(x, n, r):
    # A monic relation exists iff the last shifted column lies in the span.
    mask = (1 << max(n-r, 0))-1
    basis = {}
    for j in range(r):
        insert(basis, (x >> j) & mask)
    return not insert(basis, (x >> r) & mask)


def forced(x, n, r, space):
    mask = (1 << max(n-r, 0))-1
    basis = {}
    for u in space:
        insert(basis, u & mask)
    return not all(insert(basis, (x >> j) & mask) for j in range(r+1))


def bisections(x, n, r, space):
    if forced(x, n, r, space):
        return 1
    k = n//2
    return (bisections(x, k, r, space)
            + bisections(x >> k, n-k, r, [u >> k for u in space]))


def check_pieces():
    n = 12
    space = [0x956, 0x213]
    count = 0
    for r in (1, 2, 3):
        mask = (1 << (n-r))-1
        images = {u & mask for u in [0, *space, space[0] ^ space[1]]}
        for x in range(1 << n):
            direct = set()
            for c in range(1, 1 << (r+1)):
                image = 0
                for j in bits(c):
                    image ^= x >> j
                if image & mask in images:
                    direct.add(c)
            assert bool(direct) == forced(x, n, r, space)
            count += 1
    # Serialization, unknown shifts, truncation, and a single changed bit.
    n, d, s = 37, 2, 2
    r = d*(s*s+s)
    v = 0x1243179013
    space = [v >> j for j in range(r+1)]
    words = list(sample_words(n, d, s))
    for x in words:
        assert monic(x, n, r)
        assert forced(x ^ v, n, r, space)
        for i in range(n):
            assert bisections(x ^ v ^ (1 << i), n, r, space) <= 1 + (n-1).bit_length()
    return count, len(words)*n


def evaluation_mask(n, D, v, a):
    """Page 19 for small fields, with the basis used by field_mul."""
    J = 2*D+2
    p = (D+1)*J*v
    packed = pack(sequence([a], [1], J, v), v)
    period = sum(1 << ((D+1)*j + D) for j in bits(packed))
    return sum(period << i for i in range(0, n, p)) & ((1 << n)-1)


def corrected_words(n, d, s, D, v):
    for x in sample_words(n, d, s):
        for a in range(1 << v):
            yield x ^ evaluation_mask(n, D, v, a)


def check_windows():
    # D=1, v=3. Check all 4-tuples of distinct field elements at every phase.
    D, v = 1, 3
    J = 2*D+2
    p = (D+1)*J*v
    low = (1 << p)-1
    masks = [evaluation_mask(2*p+D, D, v, a) for a in range(1 << v)]
    count = 0
    for start in range(p):
        for chosen in combinations(masks, J):
            basis = {}
            assert all(insert(basis, (z >> (start+j)) & low)
                       for z in chosen for j in range(D+1))
            count += 1
    # Use centers and extra columns drawn from the small mask family.
    best = 0
    for x, u in product([0, *masks], repeat=2):
        hit = sum(forced(x ^ z, p+D, D, [u]) for z in masks)
        assert hit <= 2*D+1
        best = max(best, hit)
    return count, best


def sparse_member(x, n, r, D, masks):
    assert D >= 2*r
    y = x
    for i in range(D, n, D+1):
        previous = (x >> (i-2*r)) & ((1 << (2*r))-1)
        options = [b for b in (0, 1) if monic(previous | (b << (2*r)), 2*r+1, r)]
        assert len(options) <= 1
        if not options:
            return False
        if (x >> i) & 1 != options[0]:
            y ^= 1 << i
    return monic(y, n, r) and x ^ y in masks


def check_sparse():
    n, r, D = 15, 2, 4
    masks = {0, 1 << 4, (1 << 9) | (1 << 14)}
    # Independent reference, choosing all coefficients for a monic relation.
    words = set()
    for c, prefix in product(range(1 << r), repeat=2):
        x = prefix
        for i in range(n-r):
            x |= dot(c, x >> i) << (i+r)
        words.add(x)
    sums = {x ^ y for x in words for y in masks}
    for x in range(1 << n):
        assert sparse_member(x, n, r, D, masks) == (x in sums)
    # Whole first and corrected lists against the two successive tests.
    n, r, D, v = 224, 2, 4, 2
    family = {evaluation_mask(n, D, v, a) for a in range(1 << v)}
    assert all(monic(x, n, r) for x in sample_words(n, 1, 1))
    corrected = list(corrected_words(n, 1, 1, D, v))
    assert all(not forced(x, n, r, []) for x in corrected)
    assert all(sparse_member(x, n, r, D, family) for x in corrected)
    assert not sparse_member(1 << r, n, r, D, family)
    return 1 << 15, len(sums), len(corrected)


def check_two_scales():
    def compare(n, gaps, lengths, exhaustive):
        # Candidates for each visible power column. Positions are zero based.
        families = [{(v, a): evaluation_mask(n, gap-1, v, a)
                     for v in lengths for a in range(1 << v)} for gap in gaps]
        direct = {a ^ b for a, b in product(*(f.values() for f in families))}

        def accepts(x):
            for pair in product(lengths, repeat=2):
                left = x
                for gap, v, family in zip(gaps, pair, families, strict=True):
                    a = sum(((left >> ((i+1+v)*gap-1)) & 1) << i for i in range(v))
                    left ^= family[v, a]
                if not left:
                    return True
            return False

        assert gaps[1] % gaps[0] == 0 and gaps[1] > 2*max(lengths)*gaps[0]
        if exhaustive:
            # Only the initial portion of each period is needed here.
            assert {x for x in range(1 << n) if accepts(x)} == direct
        else:
            assert all(accepts(x) and not accepts(x ^ 1) for x in direct)
        return len(direct)

    return compare(16, (2, 8), (1,), True), compare(4096, (4, 32), (1, 2), False)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("Visible rank counts on 4-by-4 supports:", check_visible())
    print("Product (event-law pairs, nontrivial equality cases):", check_product())
    print("Adaptive trees (total, pathwise independent, changed on restart):", segments())
    print("Output list (length, witness, adaptive event probability):", check_list())
    print("Triangular maps (inputs, degree):",
          [all_maps(*args) for args in [(2, 1, 3, 2), (2, 2, 4, 1), (2, 3, 4, 2)]])
    print("Quadratic signs (count, sample discrepancy, graph discrepancy):", check_signs())
    print("Field laws (sample support, graph size, TV, evaluation rank):", check_graphs())
    print("Affine splits (count, identity minor histogram):", check_splits())
    print("Forced intervals (direct comparisons, changed words):", check_pieces())
    print("Mask windows (independence tests, most hits in one window):", check_windows())
    print("Sparse test (words checked, members, corrected entries caught):", check_sparse())
    print("Two mask spacings (distinct sums for two tests):", check_two_scales())
    print("All checks passed.")


if __name__ == "__main__":
    main()
