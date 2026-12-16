"""Finite checks for The rank of a candidate fibre. Python 3.10+.

All tests are deterministic. The toy encoders test the identities used in
the proof, independently of the asymptotic choice of parameters.
"""
from fractions import Fraction
from itertools import combinations, product

from check_rank import rank


def test_light_edges():
    """Exhaust every binary 4 by 4 support and every positive degree cap."""
    checks = equal = tight = 0
    for word in range(1 << 16):
        rows = [(word >> (4 * a)) & 15 for a in range(4)]
        r = rank(rows)
        col = [sum(w >> b & 1 for w in rows) for b in range(4)]
        edges = [(w.bit_count(), col[b]) for w in rows for b in range(4)
                 if w >> b & 1]
        # Equation (9), in units of 1/144, a common denominator.
        credit = sum(144 // (i * j) for i, j in edges)
        assert credit <= 144 * r
        tight += 0 < credit == 144 * r
        for lam in (1, 2, 4):
            excess = sum(max(0, w.bit_count() - lam) for w in rows)
            excess += sum(max(0, d - lam) for d in col)
            weight = sum(min(i, lam) * min(j, lam) * (144 // (i * j))
                         for i, j in edges)
            assert 144 * (len(edges) - excess) <= weight <= lam**2 * credit
        for u, v in product(range(1, 5), repeat=2):
            kept = sum(i <= u and j <= v for i, j in edges)
            assert kept <= r * u * v
            equal += 0 < kept == r * u * v
            checks += 1
    print(f"Light edges: 65536 binary matrices, {checks} degree bounds, "
          f"{equal} positive equalities")
    print(f"Endpoint: {tight} positive credit equalities, {3 * 65536} clipping tests")


def test_grid():
    # Use integer logarithms to include the exact rounding boundaries.
    cases = pairs = 0
    for k in list(range(384, 800)) + [2**b + j for b in (10, 16, 32, 64)
                                       for j in (-1, 0, 1)]:
        g = ((k - 1).bit_length() - 1).bit_length()
        for p in range(1, 13):
            w = Fraction(k + 2 * (p - 1) * g, p)
            e = [int(0 < i < p) for i in range(p + 1)]
            cuts = [0]
            t = 0
            for i in range(p):
                t += w - (e[i] + e[i + 1]) * g
                cuts.append(t // 1)
            assert cuts[-1] == t == k and len(set(cuts)) == p + 1
            for i, j in combinations(range(p + 1), 2):
                z = cuts[j] - cuts[i] + (e[i] + e[j]) * g
                assert z >= (j - i) * w - 2 * (j - i - 1) * g - 1 >= w - 1
                pairs += 1
            c0, loss = 3, g + 4
            for i in range(p):
                a = k - cuts[i + 1] - e[i + 1] * (g + c0)
                b = cuts[i] - e[i] * (g + c0)
                s = k - loss - a - b
                assert min(a, b, s) >= 0
                assert abs(s - (w - loss + (e[i + 1] + e[i]) * c0)) < 1
            cases += 1
    print(f"Grid: {cases} rounded schedules, {pairs} pairs of allocations")


def test_last_choice():
    # One initial read and a two-bit test among five free positions.
    tests = covered = 0
    for count in range(4):
        for words in combinations(range(64), count):
            for bit in (0, 1):
                kept = [w for w in words if w & 1 == bit]
                tests += 1
                if len(kept) > 2:
                    continue
                i, j = next((i, j) for i, j in combinations(range(1, 6), 2)
                            if all((w >> i ^ w >> j) & 1 == 0 for w in kept))

                def accept(x):
                    return (x >> i ^ x >> j) & 1 == 0

                assert all(accept(x) for x in kept)
                assert sum(accept(x) for x in range(bit, 64, 2)) == 16
                covered += len(kept)
    print(f"Final choice: {tests} lists after the first read, "
          f"{covered} surviving words tested for equality")


def toy_tables():
    # k=3, p=2, m=2. The cut between the intervals is one A read.
    # Both pure targets have length one and are uniform within their caps.
    parity = tuple(x.bit_count() & 1 for x in range(8))
    pure_a, pure_b = parity, parity
    ja = (1, 0, 0, 1, 1, 0, 0, 1)
    jb = (1, 0, 0, 1, 0, 0, 1, 1)
    ha = ((0, 1, 1, 1, 0, 1, 0, 0), (1, 0, 1, 0, 0, 1, 0, 1))
    hb = ((0, 1, 0, 1, 1, 0, 1, 0), (0, 1, 1, 0, 1, 0, 0, 1))

    def encode(a, b):
        i = ja[a] ^ jb[b]
        u = pure_b[b] if i else pure_a[a]
        return 2 * u + (ha[i][a] ^ hb[i][b])

    cells = {(a, b): encode(a, b) for a, b in product(range(8), repeat=2)}
    rectangles = 0
    for y in range(4):
        seen = set()
        for i, j, h in product(range(2), repeat=3):
            rows = [a for a in range(8) if ja[a] == j and ha[i][a] == h
                    and (i or pure_a[a] == y >> 1)]
            cols = [b for b in range(8) if jb[b] == i ^ j
                    and hb[i][b] == h ^ (y & 1) and (not i or pure_b[b] == y >> 1)]
            rect = set(product(rows, cols))
            assert seen.isdisjoint(rect)
            seen.update(rect)
            rectangles += bool(rect)
        assert seen == {x for x in cells if cells[x] == y}
    print(f"Toy encoder: 64 inputs, {rectangles} nonempty disjoint rectangles")
    return pure_a, pure_b, ja, jb, ha, hb, cells


def test_scores(tables):
    pure_a, pure_b, ja, jb, ha, hb, cells = tables
    tests = terms = transposed = 0
    for fixed in combinations(range(6), 2):
        for bits in product(range(2), repeat=2):
            def matches(x, shift):
                return all(x >> (j - shift) & 1 == bit
                           for j, bit in zip(fixed, bits) if shift <= j < shift + 3)

            aa = [a for a in range(8) if matches(a, 0)]
            bb = [b for b in range(8) if matches(b, 3)]
            for i, y in product(range(2), range(4)):
                # Omit prefixes already outside the caps for i.
                if (not i and len(aa) < 4) or (i and len(bb) < 2):
                    continue
                left = [a for a in aa if i or pure_a[a] == y >> 1]
                right = [b for b in bb if not i or pure_b[b] == y >> 1]
                assert len(left) * len(right) == 8
                flip = len(left) > len(right)
                small, large = (right, left) if flip else (left, right)
                hx, hy = (hb[i], ha[i]) if flip else (ha[i], hb[i])
                jx, jy = (jb, ja) if flip else (ja, jb)
                cap = max(sum(hx[x] == h for x in small) for h in (0, 1))
                for pos in sorted(set(range(6)) - set(fixed)):
                    for labels in product(range(2), repeat=2):
                        def accept(a, b):
                            return labels[(a | b << 3) >> pos & 1]

                        accepted = [(a, b) for a, b in product(left, right) if accept(a, b)]
                        want = sum(ja[a] ^ jb[b] == i and cells[a, b] == y
                                   for a, b in accepted)
                        score = total = 0
                        for z in large:
                            xs = [x for x in small
                                  if (accept(z, x) if flip else accept(x, z))]
                            for h, j in product(range(2), repeat=2):
                                value = sum(hx[x] ^ h == (y & 1) and jx[x] ^ j == i
                                            for x in xs)
                                assert 0 <= value <= cap
                                if (hy[z], jy[z]) == (h, j):
                                    score += value
                                total += value
                                terms += 1
                        assert score == want
                        # The sum over all four possibilities is four times
                        # the conditional mean, hence exactly the list count.
                        assert total == len(accepted)
                        transposed += flip
                        tests += 1
    print(f"Scores: {tests} labelled suffixes, {transposed} with sides swapped, "
          f"{terms} conditional contributions")


def test_quotient():
    """Exhaust five reads on two five-bit sides for a small instance of (12)."""
    from check_rank import dot, ev, ker, span

    k = 5
    # Five distinct nonzero columns. Every two are independent.
    cols = (1, 2, 3, 4, 5)
    h = 3
    rows = tuple(sum((c >> j & 1) << i for i, c in enumerate(cols)) for j in range(h))
    lin = (7, 25)
    assert set(span(ker(lin, k))) == set(span(rows)) and rank(lin) == k - h
    lift = [0, 4, 16, 20]
    assert [ev(lin, x) for x in lift] == list(range(4))
    words = range(32)
    offsets = [(b & 1) | (b & (b >> 1) & 2) for b in words]
    label = {(a, b): ev(lin, a) ^ offsets[b] for a, b in product(words, repeat=2)}
    counts = full = small = 0
    for s in words:
        u = s.bit_count()
        q = rank(row & s for row in rows)
        projected = {x & s for x in span(rows)}
        quotient = [min((x & s) ^ z for z in projected) for x in words]
        assert len({quotient[x] for x in lift}) == 1 << (u - q)
        assert 1 << q >= 1 + u
        if u <= 2:
            assert q == u
        for t in words:
            if t.bit_count() != u:
                continue
            hist = {}
            for (a, b), v in label.items():
                key = (a & s, b & ~t, v)
                hist[key] = hist.get(key, 0) + 1
            for b0 in sorted({b & ~t for b in words}):
                free = [b for b in words if b & ~t == b0]
                wanted = [quotient[lift[offsets[b]]] for b in free]
                for a0 in sorted({a & s for a in words}):
                    for v in range(4):
                        n = wanted.count(quotient[a0 ^ lift[v]])
                        assert hist.get((a0, b0, v), 0) == n * (1 << (h - q))
                        counts += 1
                        full += q == u
                        small += n == 0
    assert 0 < small < counts - full
    # Directly restrict the difference space using one extra output bit.
    cases = 0
    for y in range(8):
        by_col = [[a for a in words if 2 * label[a, b] + dot(a, b) == y]
                  for b in words]
        changes = {x ^ z for col in by_col for x, z in product(col, repeat=2)}
        assert rank(changes) <= h and all(ev(lin, x) == 0 for x in changes)
        for t in words:
            if t.bit_count() != 1:
                continue
            for b0 in words:
                if b0 & t:
                    continue
                choices = by_col[b0] + by_col[b0 | t]
                reps = [z[0] for z in (by_col[b0], by_col[b0 | t]) if z]
                assert rank(choices) <= rank(list(changes) + reps) <= rank(changes) + 2
                cases += 1
    print(f"Quotients: {counts} leaf/target counts, {full} full projections, "
          f"{small} empty cells, {cases} two-column span tests")


def test_feedback(tables):
    from functools import lru_cache

    pure_a, pure_b, ja, jb, _, _, cells = tables

    @lru_cache(None)
    def trees(mask, value):
        if mask.bit_count() == 3:
            return (((mask, value),),)
        paths = []
        for j in range(6):
            bit = 1 << j
            if mask & bit:
                continue
            for x in trees(mask | bit, value):
                for z in trees(mask | bit, value | bit):
                    paths.append(x + z)
        return tuple(paths)

    @lru_cache(None)
    def deficit(mask, value, y):
        # At a leaf the ideal mass in units of 1/64 is 8.
        # The real mass scaled by 2^m in these units is four times
        # its fibre count. Assign a mode only after seeing the whole path.
        rows = [(a, b) for a, b in cells if (a | b << 3) & mask == value]
        i = int(bool(mask & 7))
        pure = sum((pure_b[b] if i else pure_a[a]) == y >> 1 for a, b in rows)
        assert pure == 4
        hit = [(a, b) for a, b in rows if cells[a, b] == y]
        selected = sum(ja[a] ^ jb[b] == i for a, b in hit)
        return max(0, 8 - 4 * len(hit)), max(0, 4 - 4 * selected)

    @lru_cache(None)
    def optimal(mask, value, y):
        # Separate dynamic program on cylinders. Allow early stopping.
        hits = sum(out == y and (a | b << 3) & mask == value
                   for (a, b), out in cells.items())
        best = max(0, (64 >> mask.bit_count()) - 4 * hits)
        if mask.bit_count() < 3:
            for j in range(6):
                bit = 1 << j
                if not mask & bit:
                    both = optimal(mask | bit, value, y) + optimal(mask | bit, value | bit, y)
                    best = max(best, both)
        return best

    choices = trees(0, 0)
    assert len(choices) == 38400
    total = mixed = 0
    for y in range(4):
        worst = 0
        for path in choices:
            # Positive parts maximize the deficit over all leaf labels.
            d, q = map(sum, zip(*(deficit(m, v, y) for m, v in path)))
            assert d <= 32 + q
            worst = max(worst, d)
            mixed += len({bool(m & 7) for m, _ in path}) == 2
        assert optimal(0, 0, y) == worst
        total += worst
    print(f"Feedback: {4 * len(choices)} candidate/tree pairs, {mixed} using "
          f"both intervals, exact advantage {Fraction(total, 256)}")


if __name__ == "__main__":
    test_light_edges()
    test_grid()
    test_last_choice()
    example = toy_tables()
    test_scores(example)
    test_feedback(example)
    test_quotient()
