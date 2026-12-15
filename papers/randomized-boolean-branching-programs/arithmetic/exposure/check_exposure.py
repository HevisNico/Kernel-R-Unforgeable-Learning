"""Finite checks for adaptive exposure and restrictions. Python 3.10+.

Nicolas Breuillaud. Contributions and scope are recorded in README.md.
No dependencies beyond the standard library. Use with assertions enabled.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, exp, log, log2, sqrt
from random import Random


@cache
def split(table, bit):
    return tuple(tuple(y for x, y in enumerate(table) if x >> bit & 1 == b)
                 for b in (0, 1))


@cache
def optimum(table, k, q):
    """Exact maximum joint TV multiplied by 2*q*len(table)."""
    if len(table) == 1 << k:
        return sum(abs(q * table.count(y) - len(table)) for y in range(q))
    return max(sum(optimum(part, k, q) for part in split(table, bit))
               for bit in range(len(table).bit_length() - 1))


@cache
def trees(domain, free, k):
    """Enumerate all labelled query trees as tuples of leaf domains."""
    if len(free) == k:
        return ((domain,),)
    result = []
    for bit in free:
        rest = tuple(i for i in free if i != bit)
        branches = [trees(tuple(x for x in domain if x >> bit & 1 == b), rest, k)
                    for b in (0, 1)]
        result.extend(left + right for left, right in product(*branches))
    return tuple(result)


def tree_tests():
    for n, k, q in ((3, 1, 2), (3, 2, 4), (4, 2, 2)):
        N = 1 << n
        all_trees = trees(tuple(range(N)), tuple(range(n)), k)
        count = 1
        for d in range(k + 1, n + 1):
            count = d * count**2
        assert len(all_trees) == count <= (k + 2)**(1 << (n - k))
        # A binary leaf with a ones has L1 numerator 2*abs(2*a - size).
        totals = Counter()
        for table in product(range(q), repeat=N):
            best = optimum(table, k, q)
            if q == 2:
                bits = sum(y << i for i, y in enumerate(table))
                direct = max(sum(2 * abs(2 * (bits & mask).bit_count() - (1 << k))
                                 for mask in family)
                             for family in leaf_masks(n, k))
            else:
                direct = max(sum(abs(q * sum(table[i] == y for i in leaf)
                                     - len(leaf))
                                 for leaf in tree for y in range(q))
                             for tree in all_trees)
            assert direct == best
            # Single-bit flips generate the entire translation group.
            for j in range(n):
                shifted = tuple(table[i ^ (1 << j)] for i in range(N))
                assert optimum(shifted, k, q) == best
            totals[best] += 1
        assert sum(totals.values()) == q**N
        print(f"trees n={n} k={k} q={q}: {count} trees, {q**N} tables, "
              f"max TV histogram /{2*q*N} {sorted(totals.items())}")
        optimum.cache_clear()
        split.cache_clear()

    for n in range(1, 121):
        for k in range(1, n + 1):
            scaled = 0.0
            for d in range(k + 1, n + 1):
                scaled += log(d) / (1 << (d - k))
            assert scaled <= log(k + 2)
    print("tree logarithms: 7260 parameter pairs")


@cache
def leaf_masks(n, k):
    return tuple(tuple(sum(1 << x for x in leaf) for leaf in tree)
                 for tree in trees(tuple(range(1 << n)), tuple(range(n)), k))


def stopping_test():
    """Compare adaptive optimum with the union of bad faces through each x."""
    n, K, k, q = 4, 3, 1, 2
    N = 1 << n
    adaptive_gap = 0
    nontrivial = 0
    for table in product(range(q), repeat=N):
        best = optimum(table, k, q)
        # One free prefix read. At each child the suffix is optimized afresh.
        faces = {(bit, b): optimum(part, k, q)
                 for bit in range(n) for b, part in enumerate(split(table, bit))}
        assert best == max(faces[j, 0] + faces[j, 1] for j in range(n))
        # The union need not correspond to a single decision tree.
        pointwise = [max(faces[j, (x >> j) & 1] for j in range(n)) for x in range(N)]
        assert best * (1 << K) <= sum(pointwise)
        adaptive_gap += best * (1 << K) < sum(pointwise)
        for threshold in (0, 4, 8, 12, 16):
            bad = sum(value > threshold for value in pointwise)
            union_bound = sum(v > threshold for v in faces.values()) * (1 << K)
            assert bad <= union_bound
            assert best <= threshold * (N >> K) + 2 * q * bad
            nontrivial += 0 < bad < N
    print(f"stopping n={n} K={K} k={k}: {2**N} tables, {adaptive_gap} strict "
          f"average gaps, {nontrivial} nontrivial bad sets")
    optimum.cache_clear()
    split.cache_clear()


@cache
def mul(a, b, d):
    """Tower field of degree d, a power of two. Trace-one element = top bit."""
    if d == 1:
        return a & b
    h = d // 2
    mask = (1 << h) - 1
    a0, a1 = a & mask, a >> h
    b0, b1 = b & mask, b >> h
    p, q = mul(a0, b0, h), mul(a1, b1, h)
    return (p ^ mul(q, 1 << (h - 1), h)) | ((mul(a0 ^ a1, b0 ^ b1, h) ^ p) << h)


def power(x, exponent, d):
    y = 1
    while exponent:
        if exponent & 1:
            y = mul(x, y, d)
        x = mul(x, x, d)
        exponent >>= 1
    return y


def xor(values):
    value = 0
    for term in values:
        value ^= term
    return value


def pivots(rows):
    basis = {}
    for value in rows:
        while value:
            i = value.bit_length() - 1
            if i not in basis:
                basis[i] = value
                break
            value ^= basis[i]
    return set(basis)


def round_up(x):
    return 1 << (x - 1).bit_length()


def build(n, K):
    d = round_up((n - 1).bit_length())
    s, M = round_up(K * d), 1 << K
    assert n >= s * (M + 1) and 1 <= K <= n
    columns = [sum(power(i, j, d) << (j * d) for j in range(K)) for i in range(n)]
    rows = [sum(((c >> j) & 1) << i for i, c in enumerate(columns)) for j in range(s)]
    used = pivots(rows)
    free = sorted(set(range(n)) - used)[:s*M]
    assert len(pivots(rows + [1 << i for i in free])) == len(used) + s*M

    def inputs(x):
        z = xor(c for i, c in enumerate(columns) if (x >> i) & 1)
        coeffs = [sum(((x >> free[j*s+l]) & 1) << l for l in range(s))
                  for j in range(M)]
        return z, coeffs

    def evaluate(x):
        z, coeffs = inputs(x)
        return polynomial(coeffs, z, s)

    return s, columns, len(used), inputs, evaluate


def polynomial(coeffs, z, s):
    value = 0
    for a in reversed(coeffs):
        value = mul(value, z, s) ^ a
    return value


def span(columns):
    points = [0]
    for c in columns:
        points += [v ^ c for v in points]
    return points


def interpolation_tests():
    rng = Random(87)
    for n, K in ((12, 1), (80, 2), (600, 3)):
        s, cols, rank, inputs, evaluate = build(n, K)
        M = 1 << K
        subsets = (list(combinations(range(n), K)) if K < 3 else
                   [rng.sample(range(n), K) for _ in range(2048)])
        for J in subsets:
            assert len(set(span([cols[i] for i in J]))) == M
        trials = min(len(subsets), 16 if s <= 16 else 3)
        for J in rng.sample(subsets, trials):
            x = rng.getrandbits(n)
            z, coeffs = inputs(x)
            masks = span([1 << i for i in J])
            points = [z ^ inputs(v)[0] for v in masks]
            for v, point in zip(masks, points):
                correction = polynomial(inputs(v)[1], point, s)
                assert evaluate(x ^ v) == polynomial(coeffs, point, s) ^ correction
            # Full binary rank of the evaluation map, before output projection.
            packed = []
            for j in range(M):
                powers = [power(point, j, s) for point in points]
                for h in range(s):
                    packed.append(sum(mul(1 << h, p, s) << (i * s)
                                      for i, p in enumerate(powers)))
            assert len(pivots(packed)) == s*M
        print(f"interpolation n={n} K={K} s={s} rank(Z)={rank}: "
              f"{len(subsets)} coordinate sets, {trials} rank-{s*M} maps")
        if n == 12:
            for i in range(n):
                hist = Counter((evaluate(x), evaluate(x ^ (1 << i))) for x in range(1 << n))
                assert len(hist) == 256 and set(hist.values()) == {16}
            print("full two-entry field tables: 12 directions, 4096 offsets each, "
                  "all 256 pairs exactly 16 times")
        mul.cache_clear()


def walsh(values):
    out = list(values)
    step = 1
    while step < len(out):
        for start in range(0, len(out), step * 2):
            for i in range(start, start + step):
                a, b = out[i], out[i + step]
                out[i], out[i + step] = a + b, a - b
        step *= 2
    return out


def inverse_tests():
    n, K, r = 8, 2, 2
    N, M, q = 1 << n, 1 << K, 1 << r
    inv = [power(x, N - 2, n) for x in range(N)]
    assert inv[0] == 0 and all(mul(x, inv[x], n) == 1 for x in range(1, N))
    f = [y & (q - 1) for y in inv]
    assert set(Counter(f).values()) == {N // q}
    tested = peak = 0
    for J in combinations(range(n), K):
        shifts = span([1 << i for i in J])
        hist = [0] * (q**M)
        for x in range(N):
            hist[sum(f[x ^ v] << (r * j) for j, v in enumerate(shifts))] += 1
        spectrum = walsh(hist)
        assert spectrum[0] == N
        for mask, value in enumerate(spectrum[1:], 1):
            b = sum(bool((mask >> (i * r)) & (q - 1)) for i in range(M))
            assert abs(value) <= (2*b - 1) * (1 << (n//2)) + b
            peak = max(peak, abs(value))
            tested += 1
        # Exact Parseval identity and total variation estimate.
        centered = [q**M * c - N for c in hist]
        energy = sum(a*a for a in spectrum[1:])
        assert sum(a*a for a in centered) == q**M * energy
        assert sum(abs(a) for a in centered)**2 <= (q**M)**2 * energy
    print(f"inverse n={n} K={K} r={r}: {tested} nonzero masks "
          f"across {comb(n,K)} sets, maximum absolute bias {peak}/{N}")
    sign = [1 - 2*(v & 1) for v in inv]
    moment_tests(sign)


def moment_tests(sign):
    """Expand even powers and check disjoint-coset cancellation exactly."""
    N = len(sign)
    rng = Random(94)
    cases = terms = 0
    for d, length, t in ((0, 3, 2), (1, 2, 3), (2, 2, 2), (4, 2, 2)):
        for _ in range(4):
            basis = rng.sample([1 << i for i in range(8)], d + length)
            subgroup, reps = span(basis[:d]), span(basis[d:])
            D, B = len(subgroup), len(reps)
            assert len({u ^ v for u in reps for v in subgroup}) == B*D
            weights = [rng.choice((-1, 1)) for _ in reps]
            values = [prod_sign(sign[x ^ v] for v in subgroup) for x in range(N)]
            sums = [sum(w*values[x ^ a] for w, a in zip(weights, reps))
                    for x in range(N)]
            direct = sum(a**(2*t) for a in sums)
            expansion = paired = 0
            remaining = Counter()
            for word in product(range(B), repeat=2*t):
                mask = xor(1 << i for i in word)
                remaining[mask] += 1
            for mask, multiplicity in remaining.items():
                odd = [i for i in range(B) if mask >> i & 1]
                raw = sum(prod_sign(weights[i] * values[x ^ reps[i]] for i in odd)
                          for x in range(N))
                if not odd:
                    assert raw == N
                    paired += multiplicity
                else:
                    b = D * len(odd)
                    assert abs(raw) <= (2*b - 1)*16 + b
                expansion += raw*multiplicity
            assert expansion == direct and paired <= (2*t*B)**t
            assert direct <= N*(2*t*B)**t + (4*t*D*16 + 2*t*D)*B**(2*t)
            cases += 1
            terms += B**(2*t)
    print(f"moments: {cases} cases, {terms} ordered tuples, "
          "derivative orders 0, 1, 2, 4")


def prod_sign(values):
    out = 1
    for value in values:
        out *= value
    return out


def shrink_tests():
    rng = Random(2026)
    count = 0
    for _ in range(32):
        n, m, size = 8, 3, 100
        # Node 0 and node 1 are terminals. Indices decrease along a path.
        nodes = {i: (rng.randrange(n), rng.randrange(i), rng.randrange(i))
                 for i in range(2, size+2)}
        root = size+1
        freq = Counter(bit for bit, _, _ in nodes.values())
        live = sorted(range(n), key=lambda j: freq[j])[:m]

        def run(graph, start, x):
            while start > 1:
                bit, a, b = graph[start]
                start = b if (x >> bit) & 1 else a
            return start

        for fixed in span([1 << j for j in range(n) if j not in live]):
            redirect = {0: 0, 1: 1}
            small = {}
            for i, (bit, a, b) in nodes.items():
                if bit in live:
                    small[i] = (bit, redirect[a], redirect[b])
                    redirect[i] = i
                else:
                    redirect[i] = redirect[b if fixed >> bit & 1 else a]
            assert n * len(small) <= m * size
            for y in span([1 << j for j in live]):
                assert run(small, redirect[root], y) == run(nodes, root, y ^ fixed)
                count += 1
    print(f"branching-program contractions: 32 DAGs, {count} input comparisons")


def budgets():
    # Report logarithms of two negligible error terms using log C(n,K) <= K log n.
    print("log2(n)  K  k  r  TV-leading  log2(face-tail)<=  log2(transfer)<=")
    for h in (30, 32, 48, 64, 128, 256):
        n, K = 1 << h, h//2
        k, r = K, K//2
        d = round_up(h)
        s, M = round_up(K*d), 1 << K
        assert (M+1)*s <= n
        first = 0.5*sqrt(((1 << r)-1)/(1 << k)) + sqrt(log(k+2)/(1 << (k+1))) + M**-0.25
        tail = K*h - 2*sqrt(M)/log(2)
        transfer = K*h + (r*M-n)//2 + K + 1
        assert transfer <= K*h - n/3
        assert tail < -k and transfer < -k
        print(f"{h:7} {K:3} {k:3} {r:3} {first:11.4g} {tail:17.5g} {transfer:18.5g}")
    count = 0
    vacuous = []
    for h in range(24, 101):
        n = 1 << h
        for k in (h, 2*h, 8*h, 1 << (h//2), n//1024):
            t = min(k*k, n//(8*k))
            assert t >= 1 and t*k <= n//8
            loss = log2(2*t**3) + k*(log2(n/k) + log2(exp(1)) + 2)/t
            if loss >= k:
                vacuous.append((h, k))
            assert loss <= 1 + 6*log2(k) + max((log2(n/k) + log2(exp(1)) + 2)/k,
                                               16*k*k/n*(log2(n/k) + log2(exp(1)) + 2)) + 1e-8
            count += 1
    assert vacuous == [(h, h) for h in range(24, 32)]
    print(f"large-k budgets: {count} parameter pairs, {len(vacuous)} with loss >= k "
          "(k=log2(n) from 24 to 31)")


def challenge_tests():
    # One query on 3 bits, two output bits. Optimize each output separately.
    n, k, q = 3, 2, 4
    N = 1 << n
    choices = trees(tuple(range(N)), tuple(range(n)), k)
    strict = largest = 0
    for table in product(range(q), repeat=N):
        joint = optimum(table, k, q)
        total = 0
        shared = [0] * len(choices)
        for y in range(q):
            scores = []
            for idx, tree in enumerate(choices):
                counts = [q*sum(table[x] == y for x in leaf)-len(leaf) for leaf in tree]
                best = sum(max(v, 0) for v in counts)
                assert best == max(sum(a*b for a, b in zip(bits, counts))
                                   for bits in product((0, 1), repeat=len(tree)))
                shared[idx] += best
                scores.append(best)
            total += max(scores)
        assert 2*max(shared) == joint <= 2*total <= 2*q*N
        strict += 2*total > joint
        largest = max(largest, 2*total-joint)
    assert strict > 0
    print(f"output-first n={n} k={k} q={q}: {q**N} tables, "
          f"{strict} strict gaps, maximum gain {largest}/{2*q*N}")
    optimum.cache_clear()
    split.cache_clear()


def projected_inverse(n, r):
    """Use the same field map for the small cases and the discriminating case."""
    size = 1 << n
    result = []
    for x in range(size):
        if x % 4096 == 0:
            mul.cache_clear()
        result.append(power(x, size-2, n) & ((1 << r)-1))
    mul.cache_clear()
    return result


def moment_gap(hists, N, q, y, t):
    """Exact absolute gap between the field and independent centered moments."""
    observed = sum((q*hist[y]-N)**(2*t) for hist in hists)
    ideal = sum(comb(N, j)*(q-1)**(N-j)*(q*j-N)**(2*t) for j in range(N+1))
    assert ideal <= t**(2*t+1)*(N*q)**t*q**N
    gap = abs(observed*q**N - ideal*len(hists))
    return Fraction(gap, len(hists)*q**N*(q*N)**(2*t))


def comparison_bound(n, t):
    # Upper bound for beta(2t) used in the centered moment comparison.
    assert n % 2 == 0
    return Fraction(4*t*(1 << (n//2)) + 2*t, 1 << n)


def symbol_moments():
    n, r = 8, 2
    size, q = 1 << n, 1 << r
    f = projected_inverse(n, r)
    checked = 0
    for k in (2, 3):
        N = 1 << k
        for J in combinations(range(n), k):
            V = span([1 << i for i in J])
            hists = [Counter(f[x ^ v] for v in V) for x in range(size)]
            for y in range(q):
                for t in (1, 2, 3):
                    assert moment_gap(hists, N, q, y, t) <= comparison_bound(n, t)
                    checked += 1
    print(f"centered symbol moments: {checked} comparisons with the binomial law")

    # The 8-bit bounds are loose. Vary bits 2, 3, 4 and observe bits 0, 1.
    # Projected identity is constant on each of these faces.
    n, k, t, y = 16, 3, 1, 0
    V = span([1 << i for i in (2, 3, 4)])
    fixed_mask = sum(1 << i for i in (2, 3, 4))

    def gap(table):
        # Equal face sizes let one origin per face replace all translated origins.
        hists = [Counter(table[x ^ v] for v in V)
                 for x in range(1 << n) if not (x & fixed_mask)]
        assert len(hists) == 1 << (n-k)
        return moment_gap(hists, 1 << k, q, y, t)

    inverse_gap = gap(projected_inverse(n, r))
    identity_gap = gap([x & (q-1) for x in range(1 << n)])
    # p(1-p) - p(1-p)/8 = 21/128 for p=1/4.
    assert identity_gap == Fraction(21, 128)
    bound = comparison_bound(n, t)
    assert inverse_gap <= bound < identity_gap
    print(f"negative control n={n} k={k} r={r} y={y} t={t}: "
          f"inverse gap {inverse_gap} <= {bound} < identity gap {identity_gap}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    tree_tests()
    stopping_test()
    interpolation_tests()
    inverse_tests()
    challenge_tests()
    symbol_moments()
    shrink_tests()
    budgets()
    print("All checks passed.")

