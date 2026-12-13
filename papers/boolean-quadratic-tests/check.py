"""Finite checks for quadratic tests of random local functions.
Python 3.10+ and the standard library only.  No external input or network.
All random tests are reproducible. These checks do not prove an asymptotic bound.
"""
from collections import defaultdict, Counter
from itertools import combinations, product
from random import Random


def require(cond):
    if not cond:
        raise AssertionError("finite check failed")


def pairs(n):
    return list(combinations(range(n), 2))


def sign_mask(a):
    return sum(((x & a).bit_count() & 1) << x for x in range(16))


def truth(f, x):
    return (f >> x) & 1


def mixed(f, i, j, x):
    a, b = 1 << i, 1 << j
    return truth(f, x) + truth(f, x ^ a ^ b) - truth(f, x ^ a) - truth(f, x ^ b)


def five_bit():
    # Split on bit 4. Each half must have zero Walsh coefficients in
    # weights 0 and 1. Its weight-2 coefficients must cancel the other half's.
    masks = [sign_mask(a) for a in range(16) if a.bit_count() <= 1]
    two = [sign_mask(a) for a in range(16) if a.bit_count() == 2]
    halves = defaultdict(list)
    for f in range(65536):
        if all((f ^ m).bit_count() == 8 for m in masks):
            halves[tuple(16 - 2 * (f ^ m).bit_count() for m in two)].append(f)
    good, affine = 0, 0
    for v, fs in halves.items():
        for lo, hi in product(fs, halves.get(tuple(-a for a in v), ())):
            f = lo | (hi << 16)
            for i, j in pairs(5):
                cnt = Counter(((x >> i) & 1, (x >> j) & 1, truth(f, x)) for x in range(32))
                require(len(cnt) == 8 and set(cnt.values()) == {4})
            differences = [mixed(f, i, j, x) for i, j in pairs(5) for x in range(32)]
            coeffs = [truth(f, 0) ^ truth(f, 1 << i) for i in range(5)]
            linear = all(truth(f, x) == ((truth(f, 0) + sum(a for i, a in enumerate(coeffs)
                              if x & (1 << i))) % 2) for x in range(32))
            require(linear == (not any(z % 2 for z in differences)))
            if linear:
                affine += 1
                continue
            good += 1
            require(all(any(c * z % 4 for z in differences) for c in (1, 2, 3)))
            for pin, bit in product(range(5), range(2)):
                require(any(truth(f, x) != truth(f, x ^ (1 << i)) for i in range(5) if i != pin
                            for x in range(32) if ((x >> pin) & 1) == bit))
    require((affine, good) == (32, 520))
    print(f"5-bit truth tables, exhaustive after exact Walsh filtering: {affine + good} 2-resilient, {affine} affine, {good} non-affine")


def incidence_trees(t=5):
    # All recursive growth patterns up to a renaming of fresh variables.
    def grow(rows, n):
        if len(rows) == t:
            yield rows
            return
        for anchor in range(n):
            yield from grow(rows + [(anchor, n, n + 1, n + 2, n + 3)], n + 4)
    yield from grow([tuple(range(5))], 5)


def local_witnesses():
    num = Counter()
    trees = 0
    # Structural test independent of P. For speed, masks of all competing
    # pair terms are computed once for each tree and witness.
    for rows in incidence_trees():
        trees += 1
        sets = list(map(set, rows))
        t = len(rows)
        near = [{j for j in range(t) if sets[i] & sets[j]} for i in range(t)]
        ball = [set().union(*(near[j] for j in near[i])) for i in range(t)]
        edges = [(i, j) for i, j in pairs(t) if j in ball[i]]
        reach = [sets[i] | sets[j] for i, j in edges]
        cache = {}

        def conflicts(i, j):
            # For a pair witness every exterior choice must work structurally.
            if (i, j) in cache:
                return cache[i, j]
            if j == i:
                coords = list(combinations(rows[i], 2))
            else:
                if j in near[i]:
                    piv = sets[i] & sets[j]
                else:
                    mid, = near[i] & near[j]
                    piv = sets[mid]
                coords = list(product(sets[i] - piv, sets[j] - piv))
            require(len(coords) > 0)
            hit = 0
            for u, v in coords:
                require(u != v)
                for k, s in enumerate(sets):
                    if u in s and v in s:
                        require(k == i == j)
                for l, s in enumerate(reach):
                    if u in s and v in s and edges[l] != (i, j):
                        hit |= 1 << l
            cache[i, j] = hit
            return hit

        for e in range(t):
            far = sum(1 << l for l, (i, j) in enumerate(edges)
                      if j not in near[i] and {i, j} <= ball[e])
            incident = sum(1 << l for l, (i, j) in enumerate(edges) if e in (i, j))
            # The root is active, with a unary term if it has no partner.
            for mask in range(1 << len(edges)):
                which = (far & mask) or (incident & mask)
                if which:
                    i, j = edges[(which & - which).bit_length() - 1]
                    case = 1 if j in near[i] else 2
                else:
                    i = j = e
                    case = 0
                require(not (conflicts(i, j) & mask))
                num[case] += 1
    require(trees == 9945 and sum(num.values()) == 18252800)
    print(f"Incidence-tree growth patterns: {trees}. Active roots and interaction masks: {sum(num.values())}")
    print("  isolated / adjacent / distance two:", *(num[i] for i in range(3)))


def rows_cols(M, I, J):
    return [[M[i][j] for j in J] for i in I]


def transpose(M):
    return list(map(list, zip(*M)))


def mm(A, B, p):
    return [[sum(a * b for a, b in zip(row, col)) % p for col in zip(*B)] for row in A]


def basis(M, p):
    """Indices of a maximal independent set of columns, over the prime field."""
    A = [r[:] for r in M]
    J = []
    for j in range(len(A[0]) if A else 0):
        k = len(J)
        r = next((i for i in range(k, len(A)) if A[i][j] % p), None)
        if r is None:
            continue
        A[k], A[r] = A[r], A[k]
        inv = pow(A[k][j], -1, p)
        A[k] = [x * inv % p for x in A[k]]
        for i in range(len(A)):
            if i != k and A[i][j]:
                A[i] = [(a - A[i][j] * b) % p for a, b in zip(A[i], A[k])]
        J.append(j)
    return J


def inverse(M, p):
    n = len(M)
    A = [row + [int(i == j) for j in range(n)] for i, row in enumerate(M)]
    for j in range(n):
        k = next(k for k in range(j, n) if A[k][j])
        A[k], A[j] = A[j], A[k]
        inv = pow(A[j][j], -1, p)
        A[j] = [x * inv % p for x in A[j]]
        for i in range(n):
            if i != j:
                A[i] = [(x - A[i][j] * y) % p for x, y in zip(A[i], A[j])]
    return [row[n:] for row in A]


def schur(M, close, bad, p):
    """Complete the matrix and factor the phase with one indicator per row. Return the partition and factorisation."""
    n = len(M)
    I, J = [], []

    def short_product():
        if not I:
            return [[0] * n for _ in range(n)]
        return mm(mm(rows_cols(M, range(n), J), inverse(rows_cols(M, I, J), p), p),
                  rows_cols(M, I, range(n)), p)

    while True:
        W = bad.union(*(close[i] for i in I + J))
        Z = sorted(set(range(n)) - W)
        P = short_product()
        # Check both orientations, since the current completion may be asymmetric.
        xy = next(((i, j) for i, j in product(Z, repeat=2) if j not in close[i] and M[i][j] != P[i][j]), None)
        if xy is None:
            break
        I.append(xy[0])
        J.append(xy[1])
    defect = [[ (P[i][j] - P[j][i]) % p for j in Z] for i in Z]
    R = basis(transpose(defect), p)
    require(len(R) <= 2 * len(I))
    removed = {Z[j] for i in R for j, x in enumerate(defect[i]) if x}
    require(removed <= set().union(*(close[Z[i]] for i in R)))
    W |= removed
    Z = sorted(set(Z) - W)
    S = rows_cols(P, Z, Z)
    require(S == transpose(S))
    H = basis(S, p)
    require(len(H) <= len(I))
    V = rows_cols(S, H, range(len(Z)))
    T = inverse(rows_cols(S, H, H), p)
    if H:
        require(mm(transpose(V), mm(T, V, p), p) == S)
    else:
        require(not any(map(any, S)))
    return W, Z, S, H, V, T, len(removed)


def lift_checks(rng):
    totals = Counter()
    for p, n, count in [(2, 5, 1024), (2, 10, 250), (3, 7, 350), (5, 7, 350)]:
        for index in range(count):
            M = [[0] * n for _ in range(n)]
            for k, (i, j) in enumerate(pairs(n)):
                M[i][j] = M[j][i] = ((index >> k) & 1) if n == 5 else rng.randrange(p)
            # The Schur identity works for any symmetric proximity relation.
            probs = [0, .25, .6, 1] if n == 5 else [0, .08, .2]
            for prob in probs:
                close = [{i} for i in range(n)]
                for i, j in pairs(n):
                    if rng.random() < prob:
                        close[i].add(j)
                        close[j].add(i)
                bad = {0} if prob == .6 or (n > 5 and rng.random() < .2) else set()
                W, Z, S, H, V, T, rem = schur(M, close, bad, p)
                totals["cases"] += 1
                totals["defect"] += bool(rem)
                totals["diagonal"] += bool(p == 2 and any(S[i][i] for i in range(len(Z))))
                m = len(Z)
                # Subtract the diagonal of the *integer* lift V^t T V.
                # Reducing its diagonal mod 2 too early loses a unary sign.
                diag = [sum(V[i][r] * T[i][j] * V[j][r] for i, j in product(range(len(H)), repeat=2))
                      for r in range(m)]
                totals["carry"] += bool(p == 2 and any((diag[r] - S[r][r]) % 4 for r in range(m)))
                for x in product((0, 1), repeat=m):
                    # W terms are factored individually. Verify the whole
                    # remaining quadratic on Z after moving local residues back.
                    t = [sum(a * b for a, b in zip(r, x)) % p for r in V]
                    q = 4 if p == 2 else p
                    mult = 1 if p == 2 else pow(2, -1, p)
                    h = mult * sum(t[i] * T[i][j] * t[j] for i in range(len(t)) for j in range(len(t)))
                    h -= mult * sum(diag[i] * x[i] for i in range(m))
                    for i, j in pairs(m):
                        if Z[j] in close[Z[i]]:
                            h += 2 * mult * (M[Z[i]][Z[j]] - S[i][j]) * x[i] * x[j]
                        else:
                            require(M[Z[i]][Z[j]] == S[i][j])
                    expected = 2 * mult * sum(M[Z[i]][Z[j]] * x[i] * x[j] for i, j in pairs(m))
                    require((h - expected) % q == 0)
                    totals["points"] += 1
    require(totals["defect"] > 0 and totals["diagonal"] > 0 and totals["carry"] > 0)
    print(f"Schur and lift: {totals['cases']} cases, {totals['points']} binary points on retained rows")
    print(f"  nonempty symmetry correction: {totals['defect']}. Nonzero binary diagonal: {totals['diagonal']}")

    print("  lift diagonal differs from its bit representative modulo 4:", totals["carry"])


def transfer(rng):
    # Each free 5-bit block contributes P plus arbitrary one-bit readers.
    # The mixed difference with respect to bits 3 and 4 kills those readers.
    total = 0
    for p in (2, 3, 5):
        for _ in range(60):
            a, b = 3, 4

            def values():
                tab = [[(x & 1) ^ ((x >> 1) & 1) ^ ((x >> 2) & 1) ^ (((x >> 3) & 1) & ((x >> 4) & 1)) for x in range(32)]]
                for _ in range(5):
                    i = rng.randrange(5)
                    f = [rng.randrange(2) for _ in range(2)]
                    tab.append([f[(x >> i) & 1] for x in range(32)])
                return tab

            A, B = [values() for _ in range(a)], [values() for _ in range(b)]
            mat = [[rng.randrange(p) for _ in range(6 * b)] for _ in range(6 * a)]
            target = rows_cols(mat, range(0, 6 * a, 6), range(0, 6 * b, 6))

            def stack(tabs):
                return [[(row[x] - row[0]) % p if i == j else 0 for j, tab in enumerate(tabs) for row in tab]
                           for i in range(len(tabs)) for x in (8, 16, 24)]

            C = mm(mm(stack(A), mat, p), transpose(stack(B)), p)
            D = [[sum(s * t * C[i * 3 + k][j * 3 + l] for k, s in enumerate([-1, -1, 1])
                    for l, t in enumerate([-1, -1, 1])) % p for j in range(b)] for i in range(a)]
            require(D == target and len(basis(C, p)) >= len(basis(target, p)))
            total += 1
    print("Conditioned cut matrices with extra readers, p in {2,3,5}:", total)


def negative_control():
    # P = x0 xor x1 xor (x2 and x3). Two rows share the first two bits.
    freq = 0
    for a, b, c, d, e, f in product((0, 1), repeat=6):
        freq += (a ^ b ^ (c & d)) * (a ^ b ^ (e & f))
    require(freq == 20)
    print("Control without 2-resilience: Pr[both 1] = 20/64, uniform = 16/64, gap = 1/16")


def worked_examples():
    # Path k -- u -- i -- a -- j. Other inputs are fixed. Xor inputs
    # w in k and v in j are exterior. Varying u and v cancels the effect.
    for a, b, c, w0, u0 in product(range(2), repeat=5):
        def test(w, u, v):
            yk = w ^ u ^ b
            yi = u ^ a ^ c
            yj = a ^ v
            return (yk * yj) ^ (yi * yj)
        require(sum(test(w0, u, v) for u, v in product(range(2), repeat=2)) % 2 == 0)
        require(sum(test(w, u0, v) for w, v in product(range(2), repeat=2)) % 2 == 1)
    V = [[1, 0, 1], [0, 1, 1]]
    T = [[0, 1], [1, 0]]
    lifted = mm(transpose(V), mm(T, V, 4), 4)
    require(lifted[2][2] == 2 and lifted[2][2] % 2 == 0)
    print("Worked examples: adjacent cancellation and integer diagonal verified.")


if __name__ == "__main__":
    five_bit()
    local_witnesses()
    rng = Random(4112026)
    lift_checks(rng)
    transfer(rng)
    negative_control()
    worked_examples()
    print("All checks passed.")
