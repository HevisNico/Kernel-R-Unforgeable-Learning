"""Finite checks for One collision across resets. Run with Python 3.10+.

Integers encode words and binary polynomials, with bit i at exponent i.
Enumeration below supplies test oracles. It is not a polynomial-time voter.
"""

from itertools import combinations, product


def double_marks(bits):
    q = len(bits)
    totals = [0] * q
    for i, bit in enumerate(bits):
        totals[(i + bit) % q] += 1
    assert totals == [1 + bits[j - 1] - bits[j] for j in range(q)]
    return [j for j in range(q) if totals[j] == 2]


def word_for(d, q):
    return [int(i == (d - 1) % q) for i in range(q)]


def check_votes():
    cases = pullbacks = 0
    for q in (2, 4, 8):
        for bits in product(range(2), repeat=q):
            marked = double_marks(bits)
            assert bool(marked) == (min(bits) != max(bits))
            for viable in range(q):
                safe = bits[viable - 1] <= bits[viable]
                assert safe == (viable not in marked)
                if safe and marked:
                    for shift in range(q):
                        d = (marked[0] - shift) % q
                        assert double_marks(word_for(d, q)) == [d]
                        assert d != (viable - shift) % q
                        pullbacks += 1
                cases += 1
    print("votes:", cases, "word/label pairs,", pullbacks, "shifted collisions")


def skip(u, q, d):
    block, r = divmod(u, q - 1)
    return q * block + r + (r >= d)


def new_size(m, q, d):
    return m - (m + q - 1 - d) // q


def check_deletions():
    cases = 0
    for m in range(2, 14):
        for q in range(2, min(6, m) + 1):
            for d in range(q):
                size = new_size(m, q, d)
                assert 2 * q * (m - size) >= m
                live = [skip(i, q, d) for i in range(size)]
                assert live == [x for x in range(m) if x % q != d]
                for table in range(1 << m):
                    good = [i for i in range(m) if table >> i & 1]
                    if good and all(i % q == d for i in good):
                        continue
                    assert any(table >> i & 1 for i in live) == bool(good)
                    cases += 1
    print("safe single deletions:", cases)


def check_composition():
    runs = 0
    for n in range(1, 5):
        q = 1 << n.bit_length()
        for table in range(1 << (1 << n)):
            live = list(range(1 << n))
            while len(live) >= q:
                # The ideal voter reads the entire tiny instance here.
                bits = [int(any(table >> i & 1 for i in live[j::q]))
                        for j in range(q)]
                marks = double_marks(bits)
                d = marks[0] if marks else 0
                size = new_size(len(live), q, d)
                live = [live[skip(i, q, d)] for i in range(size)]
                assert bool(table) == any(table >> i & 1 for i in live)
            runs += 1
    print("whole deletion runs:", runs)


def linear_counts(checks, width, cap):
    """Count x in [0,cap) with every parity zero using binary elimination."""
    def block(free, start):
        pivots = {}
        for a in checks:
            x, rhs = a & ((1 << free) - 1), (a & start).bit_count() & 1
            while x:
                pos = x.bit_length() - 1
                if pos not in pivots:
                    pivots[pos] = (x, rhs)
                    break
                row, y = pivots[pos]
                x, rhs = x ^ row, rhs ^ y
            else:
                if rhs:
                    return 0
        return 1 << (free - len(pivots))
    assert 0 <= cap <= 1 << width
    total = start = 0
    for free in range(width, -1, -1):
        if (cap >> free) & 1:
            total += block(free, start)
            start += 1 << free
    return total


def outside(index, checks, width, m):
    """Indices start at 1. Return the indexed positive survivor through m."""
    lo, hi = 1, m
    while lo < hi:
        mid = (lo + hi) // 2
        if mid + 1 - linear_counts(checks, width, mid + 1) >= index:
            hi = mid
        else:
            lo = mid + 1
    return lo


def kernel_check():
    counts = unrank = 0
    for n in range(1, 6):
        for checks in product(range(1 << n), repeat=2):
            for m in range(1 << (n - 1), 1 << n):
                live = [x for x in range(1, m + 1)
                        if any((x & a).bit_count() & 1 for a in checks)]
                lost_with_zero = linear_counts(checks, n, m + 1)
                assert lost_with_zero == m + 1 - len(live)
                assert lost_with_zero >= 1 << max(0, n - 1 - len(checks))
                for i, x in enumerate(live, start=1):
                    assert outside(i, checks, n, m) == x
                    unrank += 1
                counts += 1
    print("prefix counts", counts, "survivor unrankings", unrank)


def rank(rows):
    pivots = {}
    for value in rows:
        while value:
            bit = value.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = value
                break
            value ^= pivots[bit]
    return len(pivots)


def times(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
    return result


def remainder(a, g):
    while a.bit_length() >= g.bit_length():
        a ^= g << (a.bit_length() - g.bit_length())
    return a


def parameters(n):
    s = 1
    while s < 1 << n:
        s *= 3
    return s, (1 << (2 * s)) | (1 << s) | 1


def entry(n, s, p, row, col):
    """The one-query formula, independent of polynomial long division."""
    w = (row - col) % s
    if w >= (1 << n):
        return 0
    e = col + w
    if row not in ((e,) if e < 2 * s else (e - 2 * s, e - s)):
        return 0
    return p >> w & 1


def failed_matrix(n, polynomials, label):
    s, _ = parameters(n)
    dim = 2 * s
    anchor = (label, 0, 0, 0)
    tapes = [(0, 0, 0, 0)]
    tapes.extend((0, 2, r, 0) for r in range(dim))
    tapes.extend((0, 1, 0, c) for c in range(dim))

    def rejects(j, tag, r, c):
        if tag != 3 or r >= dim or c >= dim:
            return 1
        return 1 - entry(n, s, polynomials[j], r, c)

    assert rejects(*anchor) and all(rejects(*t) for t in tapes)
    return [sum(rejects(*(a ^ b ^ z for a, b, z in zip(u, v, anchor))) << i
                for i, v in enumerate(tapes)) for u in tapes]


def frobenius(p, a, s):
    inv = pow(2, -a, 3 * s)
    out = 0
    for row in range(2 * s):
        for target in (row, 2 * s + row % s):
            src = target * inv % (3 * s)
            if src < 2 * s:
                out ^= ((p >> src) & 1) << row
    return out


def norm(p, s, g):
    w, length = p, 1
    for bit in bin(2 * s)[3:]:
        w = remainder(times(w, frobenius(w, length, s)), g)
        length *= 2
        if bit == "1":
            w = remainder(times(w, frobenius(p, length, s)), g)
            length += 1
    assert length == 2 * s
    return w


def check_field():
    tables = coefficients = powers = matrices = 0
    for n in (1, 2, 3):
        length, q = 1 << n, 1 << n.bit_length()
        s, g = parameters(n)
        d = 2 * s
        assert pow(2, d, 3 * s) == 1
        assert all(pow(2, i, 3 * s) != 1 for i in range(1, d))
        for p in range(1 << length):
            cols = [remainder(p << c, g) for c in range(d)]
            assert rank(cols) == (d if p else 0)
            for c, value in enumerate(cols):
                for r in range(d):
                    assert entry(n, s, p, r, c) == (value >> r & 1)
                    coefficients += 1
            square = p
            for a in range(d + 1):
                assert frobenius(p, a, s) == square
                square = remainder(times(square, square), g)
                powers += 1
            assert norm(p, s, g) == int(bool(p))
            # Include nonzero labels, empty labels and simultaneous viable labels.
            polynomials = [p, p ^ 1] + [0] * (q - 2)
            for j, value in enumerate(polynomials):
                rows = failed_matrix(n, polynomials, j)
                assert len(rows) == 4 * s + 1
                assert rank(rows) == (len(rows) if value else 1)
                if not value:
                    assert set(rows) == {(1 << len(rows)) - 1}
                matrices += 1
            tables += 1
    print("field:", tables, "tables,", coefficients, "entries,", powers, "powers")
    print("failed-tape matrices:", matrices, "of orders 13 and 37")


def check_cube():
    cases = 0
    for r in (0, 1, 2, 3):
        length = 1 << r
        s, g = parameters(r + 3)
        high = sum(1 << (4 * length - 2 * i) for i in range(length))
        for table in range(1 << length):
            p = high ^ table
            cube = times(p, times(p, p))
            assert cube.bit_length() <= 2 * s
            assert cube == remainder(cube, g)
            assert (cube >> (4 * length) & 1) == table.bit_count() % 2
            cases += 1
    print("parity from the cubic coefficient:", cases, "truth tables")


def annihilator(moduli, positions):
    """Build the invisible polynomial via a dependency of t+1 binary columns."""
    h = 1
    for g in moduli:
        h = times(h, g)
    pivots = {}
    for i in range(len(positions) + 1):
        col = sum(((h << i) >> pos & 1) << j for j, pos in enumerate(positions))
        vector = 1 << i
        while col:
            top = col.bit_length() - 1
            if top not in pivots:
                pivots[top] = col, vector
                break
            row, combination = pivots[top]
            col ^= row
            vector ^= combination
        else:
            return times(h, vector)
    raise AssertionError("more independent columns than rows")


def check_transcripts():
    cases = 0
    length = 8
    for count in range(3):
        for moduli in product(range(2, 16), repeat=count):
            degree = sum(g.bit_length() - 1 for g in moduli)
            for t in range(length - degree):
                for positions in combinations(range(length), t):
                    p = annihilator(moduli, positions)
                    assert 0 < p < 1 << length
                    assert p.bit_length() <= degree + t + 1
                    assert all(remainder(p, g) == 0 for g in moduli)
                    assert all((p >> i & 1) == 0 for i in positions)
                    cases += 1
    print("mixed zero transcripts:", cases)


def check_singletons():
    cases = 0
    for n in range(1, 4):
        size = (1 << n.bit_length()) * (1 << n)
        for hit in range(size):
            failed = [x for x in range(size) if x != hit]
            for a in failed:
                rows = [sum(int(u ^ v ^ a != hit) << i
                            for i, v in enumerate(failed)) for u in failed]
                assert rank(rows) == size - 1
                cases += 1
    print("singleton/failed-anchor pairs of full binary rank:", cases)


def check_final_gate():
    """Exhaust the t=3 final-gate projection. All masks inside sums are omitted."""
    h = 4
    # Positions 0..7 are the two input bundles. Then come the 15 products,
    # four outgoing shares of their sum, the separate product and a leading 1.
    z_bit = 27
    groups = [[] for _ in range(4)]
    for a, b in product(range(16), repeat=2):
        ab = 2 * (a.bit_count() & 1) + (b.bit_count() & 1)
        terms = sum(((a >> i & 1) & (b >> j & 1)) << (4 * i + j)
                    for i, j in product(range(h), repeat=2))
        prefix = terms & 0x7fff
        z = terms >> 15
        for free in range(8):
            last = (prefix.bit_count() + free.bit_count()) & 1
            y = free | (last << 3)
            assert (z ^ (y.bit_count() & 1)) == int(ab == 3)
            row = a | (b << 4) | (prefix << 8) | (y << 23) | (z << z_bit)
            groups[ab].append(row | (1 << 28))
    assert all(len(set(g)) == 512 for g in groups)
    assert all(sum(x >> z_bit & 1 for x in g) == 128 for g in groups)

    def supports(group):
        return [sum(((x >> i) & 1) << j for j, x in enumerate(group))
                for i in range(28)]

    # Equal all-ones moments through order three determine each joint table.
    supports_by_group = [supports(g) for g in groups]
    moments = 0
    for degree in (1, 2, 3):
        for chosen in combinations(range(28), degree):
            counts = []
            for group in supports_by_group:
                mask = (1 << 512) - 1
                for pos in chosen:
                    mask &= group[pos]
                counts.append(mask.bit_count())
            assert len(set(counts)) == 1
            moments += 1
    failed = groups[0] + groups[1] + groups[2]
    base = rank(failed)
    assert rank(failed + groups[3]) == base + 1
    assert rank(failed + [x ^ (1 << z_bit) for x in groups[3]]) == base
    # Even allowing a constant, no affine prediction with <= 3 earlier bits.
    cols = supports(failed)
    for count in range(4):
        for chosen in combinations(range(z_bit), count):
            discrepancy = cols[z_bit]
            for i in chosen:
                discrepancy ^= cols[i]
            assert discrepancy.bit_count() not in (0, len(failed))
    print("last AND projection: 2048 rows,", moments, "moments per input pair,",
          "ranks", base, "and", base + 1)


def check_controls():
    """Test the underlying single-control construction before sharing."""
    def record(b, u, v):
        # x and r are in u. First compute NOT x, then r AND (NOT x).
        x, r = u & 1, u >> 1
        data = [1, b, x, r, v & 1, v >> 1, 1 ^ b]
        y = 0
        for i in range(2):
            w = x ^ 1 if i == 0 else r & y
            c = b & (v >> i & 1)
            y = w ^ c
            data += [w, c, y]
        return sum(bit << i for i, bit in enumerate(data)), y & (1 ^ b)

    failures = []
    actual = []
    for b, u, v in product(range(2), range(4), range(4)):
        row, hit = record(b, u, v)
        assert hit == int(b == 0 and u == 2)
        actual.append(row)
        y_weight = (row >> 9 & 1) + (row >> 12 & 1)
        if ((b and u.bit_count() + y_weight <= 2)
                or (not b and u == 0 and v.bit_count() <= 1)):
            assert not hit
            failures.append(row)
    assert rank(failures) == rank(actual)
    print("single control:", len(failures), "failures span 32 edited runs")



if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are enabled")
    check_votes()
    check_deletions()
    check_composition()
    check_controls()
    check_final_gate()
    kernel_check()
    check_field()
    check_cube()
    check_transcripts()
    check_singletons()
