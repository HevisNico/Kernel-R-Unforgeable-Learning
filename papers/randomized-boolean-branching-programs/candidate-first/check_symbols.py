"""Finite checks for symbols.tex. Run with Python 3.10+ and assertions.

The field example tests (2) with smaller windows. A separate three-column
example tests both binary ranks, a global syndrome and recovery with partial
reads. No small instance is claimed to realize the asymptotic parameters.
"""

from collections import Counter
from itertools import combinations, product

from check_rank import dot, ev, rank, span
from check_slots import field


def xor(values):
    out = 0
    for x in values:
        out ^= x
    return out


def subsets(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y - 1) & x


def masks():
    """Enumerate rotation sets and check the carry into the high window."""
    cases = products = 0
    for r in range(4, 12):
        n = (1 << r) - 1
        for w in range(3, r):
            B = 1 << (r - w)
            for b in range(2, w):
                good = {a for a in range(1 << w) if "0"*b in f"{a:0{w}b}"}
                high = good | {a+1 for a in good}
                C = {a*B + j for a in high for j in range(B)}
                S = {a for a in range(n)
                     if all("0"*b in (f"{a:0{r}b}"*2)[i:i+w] for i in range(r))}
                assert S == {2*a % n for a in S}
                assert max(C) <= n-B
                assert len(C) <= 2*len(good)*B
                assert all(a+j in C for a in S for j in range(B))
                products += len(S)*B
                cases += 1
    print(f"Windows: {cases} rotation sets, {products} exponent sums")


def codes():
    """Evaluate every binary word of S on F_32^*. Check both products."""
    r, n, B = 5, 31, 2
    mul = field(32, 0b100101)
    powers = [[1]*n]
    for _ in range(n-1):
        powers.append([mul[z][x] for z, x in enumerate(powers[-1], 1)])

    def tr(x):
        a = x
        for _ in range(r-1):
            x = mul[x][x]
            a ^= x
        assert a in (0, 1)
        return a

    # Window 4, run 2. There is one nonconstant orbit of length 5.
    S = {a for a in range(n)
         if all("00" in (f"{a:05b}"*2)[i:i+4] for i in range(r))}
    assert S == {0, 1, 2, 4, 8, 16}
    hi = {i for i in range(16) if "00" in f"{i:04b}"}
    C = {i for i in range(n) if i//B in hi or i//B-1 in hi}
    R = set(range(B))
    E = {(tuple(z ^ tr(mul[a][x]) for x in range(1, n+1)))
         for z in range(2) for a in range(32)}
    assert len(E) == 1 << len(S)
    assert Counter(map(sum, E)) == {0: 1, 15: 31, 16: 31, 31: 1}

    def dual(A):
        # The nonzero evaluation points have odd cardinality.
        return {i for i in range(n) if -i % n not in A}

    def orthogonal(x, y):
        return xor(mul[a][b] for a, b in zip(x, y)) == 0

    tests = 0
    for e in E:
        for inputs, outputs in ((R, C), (dual(C), dual(R))):
            for i in inputs:
                word = [a*b for a, b in zip(e, powers[i])]
                for j in dual(outputs):
                    assert orthogonal(word, powers[j])
                    tests += 1
    # Shortening on the support of every mask and its cyclic intervals.
    short = 0
    supports = {sum(x << i for i, x in enumerate(e)) for e in E}
    supports.update(((1 << a)-1) << b for a in range(n+1) for b in range(n-a+1))
    for A in [C, dual(R), R, dual(C)]:
        rows = [sum(mul[1 << j][x] << (r*t) for t, x in enumerate(powers[i]))
                for i in A for j in range(r)]
        assert rank(rows) == r*len(A)
        for mask in supports:
            bits = sum(31 << (r*i) for i in range(n) if mask >> i & 1)
            dim = len(rows)-rank(x & ~bits for x in rows)
            assert n*dim <= r*len(A)*mask.bit_count()
            short += 1
    print(f"Column codes: {len(E)} binary masks, {tests} orthogonality tests, "
          f"{short} shortened dimensions")


def frames():
    """Condition the inverse transpose on one column and test its law."""
    D = 15
    # M^t D = 1, so xor of the rows is the first coordinate vector.
    maps = [rows for rows in product(range(1, 16), repeat=4)
            if xor(rows) == 1 and rank(rows) == 4]
    assert len(maps) == 1344
    primal = [Counter() for _ in range(16)]
    dual = [Counter() for _ in range(16)]
    for rows in maps:
        for x in range(1, 16):
            primal[x][ev(rows, x)] += 1
            j = xor(rows[i] for i in range(4) if x >> i & 1)
            dual[j][x] += 1
    checks = 0
    for x in range(1, 16):
        for table, allowed in ((primal[x], {a for a in range(1, 16)
                                           if dot(a, D) == dot(x, 1)}),
                               (dual[x], {D} if x == 1 else set(range(1, D)))):
            assert set(table) == allowed and len(set(table.values())) == 1
            for mask in range(16):
                counts = Counter()
                for y, count in table.items():
                    counts[y & mask] += count
                if len(table) > 1:
                    assert max(counts.values()) * (1 << mask.bit_count()) <= 4*len(maps)
                checks += 1
    print(f"Frames: {len(maps)} invertible completions, {checks} restrictions")


def partial_reads():
    """Three columns of four pairs. Swap all three or none.

    Each parity space is a mixed repetition of four bits. The two offsets
    differ by 2703. The last lift coordinate can change that difference by
    8. The syndrome on the first sides is their total parity.
    """
    rows = ((10, 13, 15, 11, 10, 7, 12, 9, 4, 14, 2, 3),
            (8, 4, 9, 14, 15, 9, 13, 7, 1, 5, 9, 10))
    U = [tuple(ev(m, 1 << j) for j in range(4)) for m in rows]
    W = [span(u) for u in U]
    for m, words in zip(rows, W):
        assert all(rank(m[i:i+4]) == 4 for i in (0, 4, 8))
        assert xor(m) == 0
        assert all(dot(p, 4095) == 0 for p in words)
        assert any(dot(p, 15) for p in words)  # Restricting one column could fail.

    # Test every enlargement by one pair against direct projected images.
    passes = []
    tests = 0
    for D in range(4096):
        good = True
        for i in range(12):
            S = D | (1 << i)
            for m, words in zip(rows, W):
                size = len({v & S for v in words})
                assert size == 1 << rank(m[j] for j in range(12) if S >> j & 1)
                good &= size == 1 << S.bit_count()
                tests += 1
        if good:
            passes.append(D)
    assert any(d.bit_count() >= 2 for d in passes)

    passing = []
    for H in range(4096):
        for delta in (2703, 2703 ^ 8):
            cols = (*U[0], *U[1], delta)
            image = {(p ^ q ^ e*delta) & H
                     for p in W[0] for q in W[1] for e in range(2)}
            assert len(image) == 1 << rank(x & H for x in cols)
            if len(image) != 512:
                break
        else:
            passing.append(H)
    # All have exactly three hits per column. Sizes alone cannot decide.
    partial = [4095 ^ sum(1 << (4*i+j) for i, j in enumerate(missing))
               for missing in product(range(4), repeat=3)]
    passed = set(partial) & set(passing)
    assert len(passed) == 12
    print(f"Partial reads: {tests} projections, {len(passes)} robust double sets, "
          f"{len(passing)} hit sets passing both lifts")
    print(f"Three hits per column: {len(passed)} pass, {len(partial)-len(passed)} fail")

    decoded = translated = 0
    for H in sorted(passed):
        D = next(d for d in passes if d and d & ~H == 0)
        cosets = [{a: min((a ^ p) & H for p in words) for a in subsets(H)}
                  for words in W]
        for y, bit in product((0, 671, 2085), range(2)):
            coeffs = (y, y ^ 2703 ^ bit*8)
            seen = set()
            for a, e in product(subsets(H), range(2)):
                obs = tuple(cosets[i][(a ^ e*b) & H] for i, b in enumerate(coeffs))
                assert obs not in seen
                seen.add(obs)
                decoded += 1
            # Exhaust pure ambiguities for a fixed choice of representative.
            for i, b in enumerate(coeffs):
                for v, p, shift, e in product((0, H), W[i], W[i], range(2)):
                    # x'=(v,v+p), translation=(shift,shift+b)
                    v0, p0 = v ^ (e*p) ^ shift, p ^ b
                    assert dot(v0, 4095) == dot(v, 4095)
                    a = (v0 ^ (e*p0)) & H
                    assert cosets[i][(a ^ (e*b)) & H] == cosets[i][v & H]
                    assert ((p0 ^ b) & D) == p & D
                    assert v0 ^ shift ^ (e*(p0 ^ b)) == v
                    translated += 1
    print(f"Two modes: {decoded} distinct decodings, {translated} transports")


def hyperplanes():
    """Check the seed distribution on every affine hyperplane in 8 bits."""
    mul = field(16, 0b10011)
    worst = cases = 0
    for a in range(256):
        for b in range(1 + bool(a)):
            counts = Counter(mul[x >> 4][x & 15] for x in range(256) if dot(a, x) == b)
            n = sum(counts.values())
            # 2*n*TV is integral for these dimensions.
            excess = sum(abs(counts[i]-n//16) for i in range(16))
            assert 4*excess <= 2*n
            worst = max(worst, 128*excess//n)
            cases += 1
    print(f"Syndrome product: {cases} affine laws, worst variation {worst}/256")


def shared_list():
    """K=2 on eight indices. A local pattern forbids one field value.

    Check every pair of patterns selected after seeing the entire list.
    Two colliding values at distinct indices are impossible for good lists.
    """
    mul = field(8, 0b1011)
    lists = [tuple(mul[a][x] ^ b for x in range(8)) for a, b in product(range(8), repeat=2)]
    for i, j in combinations(range(8), 2):
        assert len({(row[i], row[j]) for row in lists}) == 64
    bad = cases = 0
    for row in lists:
        if max(Counter(row).values()) >= 2:
            bad += 1
            continue
        for i, j in product(range(8), repeat=2):
            assert sum(x in (i, j) for x in row) <= 2
            cases += 1
    assert bad == 8
    print(f"Shared list: {len(lists)} headers, {bad} excluded, {cases} joint tests")


def slot_caps():
    """Only sums on K-subsets are available. Test every sorted histogram.

    Scale by N so eta=K/N costs K integer units per slot. The cap is N.
    For each histogram take the largest p in [0,1] allowed by the K smallest.
    """
    from itertools import combinations_with_replacement
    cases = passing = losses = nontrivial = 0
    for N, K in ((4, 1), (6, 2), (8, 2), (9, 3), (9, 1)):
        for hist in combinations_with_replacement(range(N+3), N):
            cases += 1
            # p*N = min(N, mean of K smallest + 2K). Keep denominator K.
            pnk = min(N*K, sum(hist[:K])+2*K*K)
            floor = pnk-2*K*K
            assert sum(K*x < floor for x in hist) < K
            kept = sum(min(N, x) for x in hist)
            assert K*kept >= N*(pnk-3*K*K)
            # A worst choice removes the largest K-1 slots. The remaining
            # slots each lose at most K, including previously small slots.
            net = sum(max(0, min(N, x)-K) for x in hist[:N-K+1])
            assert K*net >= N*(pnk-5*K*K)
            passing += floor > 0
            nontrivial += pnk > 5*K*K
            losses += kept < sum(hist)
    assert losses > 0 and nontrivial > 0
    print(f"Small subsets: {cases} profiles, {passing} positive floors, "
          f"{losses} truncated profiles, {nontrivial} positive final bounds")


def slot_polynomial():
    """Joint laws and arbitrary shifts for the final slot evaluations."""
    mul = field(8, 0b1011)
    K, N = 4, 8
    coeffs = list(product(range(8), repeat=K))

    def values(c):
        def at(x):
            y = 0
            for b in reversed(c):
                y = mul[y][x] ^ b
            return y

        return tuple(at(x) for x in range(N))

    words = [values(c) for c in coeffs]
    projections = 0
    for S in combinations(range(N), K):
        assert len({tuple(w[i] for i in S) for w in words}) == 8**K
        projections += 1
    shifted = 0
    for a, b in zip(coeffs, reversed(coeffs)):
        d = (b[0], a[2], b[2], a[0])
        assert values([x ^ y for x, y in zip(a, d)]) == tuple(
            x ^ y for x, y in zip(values(a), values(d)))
        shifted += 1
    # In each slot allow just one bad common value. A choice of K slots
    # fixes a unique polynomial. The bad values need not form a codeword.
    counts = []
    for bad in ((0,)*N, tuple(mul[i][mul[i][mul[i][i]]] for i in range(N)),
                (1, 0, 7, 6, 3, 5, 4, 2)):
        tails = sum(sum(x == y for x, y in zip(w, bad)) >= K for w in words)
        assert 1 <= tails <= projections
        counts.append(tails)
    assert max(counts) == projections
    print(f"Slot polynomial: {projections} bijective projections, {shifted} shifts, "
          f"failure counts {counts} out of {len(words)}")


def budgets():
    """Integer checks independent of hidden constants in the rate increase."""
    cases = 0
    for d0 in range(16, 43):
        for D in (2**d0, 2**(d0-1)+1):
            root = 1 << ((d0+1)//2)
            for z in {1, root//d0, D//(d0*d0)}:
                i = z+8
                J = 4*d0
                inv_beta = 1 << (22+(J-1).bit_length())
                assert 2*J*2**16 + 256 <= inv_beta
                # Check K*D <= U < 2*K*D at both ends. K independent
                # evaluations suffice and the subset cost is <= U/8.
                for e in (8, 12, 32, 54):
                    K = 1 << e
                    for U in (K*D, 2*K*D-1):
                        assert J.bit_length()+K*(i+2) < U//8
                        assert K*(128*D-i-2) >= 24*U
                        assert 2*J*(2**16)*U + K*256*D <= inv_beta*U
                        cases += 1
    print(f"Slot budgets: {cases} integer comparisons at both rounding endpoints")


if __name__ == "__main__":
    masks()
    codes()
    frames()
    partial_reads()
    hyperplanes()
    shared_list()
    slot_caps()
    slot_polynomial()
    budgets()
