"""Finite checks for slots.tex with Python 3.10+ and assertions enabled.

Small instances test the identities separately. Large integers test length
budgets with illustrative fixed constants. Neither verifies the asymptotic
extractor inputs nor establishes the theorem.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from check_rank import ev, ker, on, span


def field(size, modulus):
    def mul(a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a >= size:
                a ^= modulus
        return result

    table = [[mul(a, b) for b in range(size)] for a in range(size)]
    assert all(len(set(row)) == size for row in table[1:])
    return table


def clusters():
    """Compare the fourth-moment calculation against exact cluster counts."""
    mul = field(4, 7)
    perms = [tuple(mul[a][x] ^ b for x in range(4))
             for a in (1, 2, 3) for b in range(4)]
    for i, j in combinations(range(4), 2):
        assert len({(p[i], p[j]) for p in perms}) == 12
    cases = 0
    for blocks in (2, 4):
        # A fixed block (label zero) in each of two clusters.
        hist = {s: [sum(1 for x in range(4)
                        if (s >> x) & 1 and p[x] < 4 // blocks)
                    for p in perms] for s in range(16)}
        for s, t in product(range(16), repeat=2):
            k = s.bit_count() + t.bit_count()
            deviations = [blocks*(a+b)-k for a, b in product(hist[s], hist[t])]
            assert sum(deviations) == 0
            assert sum(x*x for x in deviations) <= 144*k*blocks
            assert sum(x**4 for x in deviations) <= (
                144 * (16*k*blocks**3 + 3*k*k*blocks**2))
            cases += 1
    print(f"Affine permutations and cluster moments passed for {cases} free sets and levels.")


def retained():
    """Use a replicated [4,2] code, a syndrome selecting a partition and two slots."""
    # The coordinates of the two copies alternate.
    code = span((0b00111111, 0b11110011))
    checks = ker(code, 8)
    block_checks = ker((0b0111, 0b1101), 4)
    h = (0b00000011, 0b00110000)
    assert on(h, code) == 0
    # In each cluster the seed may exchange its two copies.
    rows = {}
    for w in range(4):
        swap = ((w & 1), 0, (w & 1), (w >> 1))
        lift = lambda r, i: sum(1 << (2*j + (swap[j] ^ i))
                                for j in range(4) if (r >> j) & 1)
        local = [tuple(lift(r, i) for r in block_checks) for i in range(2)]
        assert all(on(ds, code) == 0 for ds in local)
        rows[w] = (local[0][w & 1], local[1][w >> 1])
    rng = Random(100)
    total = distinct = repeated = differing = successes = 0
    for free in combinations(range(8), 5):
        dirs = [1 << i for i in free]
        pts = span(dirs)
        outside = span(1 << i for i in range(8) if i not in free)
        # For each syndrome test one extra linear map on the residual space.
        Q = {w: tuple(rng.choice(span(checks)) for _ in range(3)) for w in rows}
        keep = {}
        for w in rows:
            res = [v for v in pts if ev(h+rows[w], v) == 0]
            keep[w] = on(Q[w], res) == on(checks, res)
        for query in dirs:
            leaf = [v for v in pts if not (v & query)]
            residual = [v for v in leaf if ev(h, v) == 0]
            good = {w for w in rows if keep[w] and on(rows[w], residual) == 2}
            differing += 0 < len(good) < 4
            for origin in outside:
                for target in range(4):
                    # Only the translated accepting leaf is used for mass.
                    matches, expected = Counter(), Counter()
                    ids = {}
                    for v in pts:
                        x = origin ^ v
                        w = ev(h, x)
                        slot = w >> 1
                        if not (v & query) and w in good:
                            expected[slot] += F(1, 4)
                        if keep[w] and ev(rows[w], x) == target:
                            key = (w, ev(Q[w], x))
                            if key in ids:
                                assert ids[key] == ev(checks, x)
                                repeated += 1
                            else:
                                distinct += 1
                            ids[key] = ev(checks, x)
                            if not (v & query):
                                matches[slot] += 1
                    for slot in range(2):
                        assert matches[slot] >= expected[slot]
                        successes += expected[slot] > 0
                    total += 1
    assert min(differing, repeated, successes) > 0
    print(f"Conditional ranks and identifiers passed for {total} translated tests, "
          f"{distinct} first occurrences and {repeated} repetitions.")


def shifted():
    """Enumerate all field arguments in GF(16) and compare with root counts."""
    M = field(16, 0x13)
    field_elements = range(16)
    inv = [0] + [M[i].index(1) for i in range(1, 16)]

    def trace(x):
        result = 0
        for _ in range(4):
            result ^= x
            x = M[x][x]
        return result

    theta = next(x for x in field_elements if trace(x) == 1)
    den = {(z, c): [M[x ^ c][x ^ c] ^ M[z][x ^ c] ^ M[theta][M[z][z]]
                    for x in field_elements] for z in range(1, 16)
           for c in field_elements}
    assert all(0 not in seq for seq in den.values())
    for z, w in combinations(range(1, 16), 2):
        assert not ({tuple(den[z, c]) for c in field_elements} &
                    {tuple(den[w, c]) for c in field_elements})
    rng = Random(94)
    cases = 0
    for length in (1, 2, 3, 4):
        for _ in range(128):
            tags = rng.sample(range(1, 16), length)
            shifts = [rng.randrange(16) for _ in tags]
            offsets = [rng.randrange(16) for _ in tags]
            masks = [rng.randrange(1, 16) for _ in tags]
            roots = observed = predicted = 0
            for a in field_elements:
                coeffs = [M[m][inv[den[z, c][a]]]
                          for z, c, m in zip(tags, shifts, masks)]
                leading = constant = 0
                for coef, off in zip(coeffs, offsets):
                    leading ^= coef
                    constant ^= M[coef][off]
                if not leading:
                    roots += 1
                    predicted += 16 * (-1)**trace(constant)
                for b in field_elements:
                    value = 0
                    for coef, off in zip(coeffs, offsets):
                        value ^= M[coef][b ^ off]
                    observed += (-1)**trace(value)
            assert roots <= 2 * length - 2
            assert observed == predicted and abs(observed) <= 16*roots
            cases += 1
    print(f"All {len(den)} shifted denominators and {cases} parity sums passed over GF(16).")


def lists():
    """Check interpolation on distinct shifted input pairs and fractional caps."""
    M = field(4, 7)
    tables = []
    for c in product(range(4), repeat=4):
        vals = []
        for x in range(4):
            v = 0
            for y in c:
                v = M[x][v] ^ y
            vals.append(v & 1)
        tables.append(vals)
    assert set(Counter(map(tuple, tables)).values()) == {16}
    seen = 0
    for d, e, target in product(range(2), repeat=3):
        hist = Counter()
        for table in tables:
            counts = tuple((table[d ^ u] == target) + (table[2+(e ^ u)] == target)
                           for u in range(2))
            hist[counts] += 1
            seen += 1
        for x, y in product(range(3), repeat=2):
            assert hist[x, y] == 16*comb(2, x)*comb(2, y)
    caps = 0
    for counts in product(range(5), repeat=4):
        for num in range(9):
            cap = F(num, 2)
            deficit = max(sum((cap - counts[i] for i in range(4) if s >> i & 1), F())
                          for s in range(16))
            assert 4*cap - deficit == sum(min(cap, w) for w in counts)
            assert sum(min((num+1)//2, w) for w in counts) >= 4*cap-deficit
            caps += 1
    print(f"Interpolation and list counts passed for {seen} cases, plus {caps} cap identities.")


def budgets():
    """Illustrative widths, independent of the existence constants of Theorem B."""
    log = lambda x: (x - 1).bit_length()
    cases = 0
    for D, u, delta_exp in product((4096, 6144, 8192), (7, 11), (32, 48)):
        n = 1 << D
        J = 4 << delta_exp
        R0 = 128 << u
        R = R0 * D
        C = (16*R0*J**2) << (2*u)
        for k in (1 << ((D+2)//3), n >> 1000, n // D, n//2, n-(n >> delta_exp)):
            P = 1 << max(512, log(10**5 * log((4*n + k-1)//k)))
            U = (n >> 256)//(P*P)
            g = log(2*(k+2))
            h = log((U + g-1)//g)
            N = 1 << ((U//D).bit_length() - 1)
            M = (1 << (h + log(C*g)))//N
            assert U < 2*N*D <= 2*U and U <= g << h < 2*U
            assert C*D <= M < 8*C*D
            a, b = D//32, (P*D) << 32
            assert 0 < a < b and k-b-a-log(C*g) > k//2
            t = (2048*U+D-1)//D
            r = 1 << log(100*U + 4*t*(b + delta_exp + 2 + u + 1))
            assert (2*r + N*R) * P < n >> 96
            assert 12*t*J*J << (2*u + D//64) <= (M*N) << a
            assert log(4*t)+2*t*(b+delta_exp+2+u)+32*U <= r
            assert 24*U + N <= (N*R) >> (1+u)
            p1, p2 = 1 << (D//12), 1 << (D//8)
            s = 1 << log(D**3 + R)
            assert M << a <= p1 and p1*p2*s < k//2
            assert p1*(D**3+R)+D < R*p2
            cases += 1
    print(f"All {cases} sample budgets passed for the two projections and the list table.")


if __name__ == "__main__":
    clusters()
    retained()
    shifted()
    lists()
    budgets()
