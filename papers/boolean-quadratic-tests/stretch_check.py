"""Finite checks for Quadratic tests at polynomial output lengths.

Python 3.10+ and the standard library. Vectors are integer masks.
The tests concern finite polynomial identities, not asymptotic probabilities.
"""

from fractions import Fraction
from itertools import combinations
from math import comb
from random import Random


def require(statement):
    if not statement:
        raise AssertionError("finite check failed")


def bits(items):
    return sum(1 << i for i in items)


def masks(n, size):
    return [bits(index) for index in combinations(range(n), size)]


def walsh(values):
    out = list(values)
    step = 1
    while step < len(out):
        for start in range(0, len(out), 2 * step):
            for j in range(start, start + step):
                x, y = out[j], out[j + step]
                out[j], out[j + step] = x + y, x - y
        step *= 2
    return out


def symmetric_numerator(b, degree, weight):
    # Choose i ones on the mask and j ones outside it.
    return sum(comb(weight, i) * comb(b - weight, j)
               * (-1)**((i + comb(i + j, degree)) % 2)
               for i in range(weight + 1) for j in range(b - weight + 1))


def sharp_family():
    print("Section 2. Symmetric cores (mask order starts at zero).")
    print(" k  D  b  d    mask      signed mean")
    checked = 0
    for k in range(3, 17):
        degree = k // 2 + 1
        b = k + degree - 1
        require(b - degree + 1 == k and 2 * degree > k)
        require(k + b == 5 * k // 2)
        nums = [symmetric_numerator(b, degree, r) for r in range(b + 1)]
        require(sum(comb(b, r) * w*w for r, w in enumerate(nums)) == 1 << (2*b))
        r = next(i for i, w in enumerate(nums) if w)
        first = (1 << r) - 1
        if b <= 16:
            direct = walsh((-1)**(comb(x.bit_count(), degree) % 2)
                           for x in range(1 << b))
            require(all(val == nums[v.bit_count()] for v, val in enumerate(direct)))
            require(next(v for v, val in enumerate(direct) if val) == first)
            checked += len(direct)
        mean = Fraction(nums[r], 1 << b)
        print(f"{k:2} {degree:2} {b:2} {k+b:2} {first:7} {str(mean):>16}")
    print(f"  Walsh coefficients cross-checked independently: {checked}.")


def mul(f, g):
    # The algebra with x_i^2 = 0. Return a bit vector indexed by monomial masks.
    out = 0
    for a in f:
        for b in g:
            if not (a & b):
                out ^= 1 << (a | b)
    return out


def gamma(f):
    out = 0
    for a, b in combinations(f, 2):
        if not (a & b):
            out ^= 1 << (a | b)
    return out


def subset_transform(values):
    # Inclusion-exclusion over Z/4, using only additions and subtractions.
    out = list(values)
    for i in range((len(out) - 1).bit_length()):
        bit = 1 << i
        for x in range(len(out)):
            if x & bit:
                out[x] = (out[x] - out[x ^ bit]) % 4
    return out


def phase_coefficients():
    rng = Random(4112026)
    checked = odd = nonzero = 0
    for degree in (2, 3, 4):
        n = 2 * degree + 1
        top = masks(n, degree)
        lower = [x for x in range(1 << n) if x.bit_count() < degree]
        pairs = list(combinations(range(3), 2))
        high = masks(n, 2 * degree)
        for _ in range(16):
            rows = [rng.sample(top, 5) for i in range(3)]
            polys = [row + rng.sample(lower, 4) for row in rows]
            outputs = [tuple(sum((x & a) == a for a in row) % 2 for row in polys)
                       for x in range(1 << n)]
            diag = [gamma(row) for row in rows]
            cross = [mul(rows[i], rows[j]) for i, j in pairs]
            for mask in range(64):
                h = [(mask >> i & 1) + 2 * rng.randrange(2) for i in range(3)]
                links = [p for i, p in enumerate(pairs) if mask >> (3 + i) & 1]
                actual = subset_transform(
                    (sum(c*y for c, y in zip(h, word))
                     + 2 * sum(word[i]*word[j] for i, j in links)) % 4
                    for word in outputs)
                expected = 0
                for i, v in enumerate(diag + cross):
                    if mask >> i & 1:
                        expected ^= v
                require(all(actual[w] == 2 * (expected >> w & 1) for w in high))
                require(not any(actual[w] for w in range(1 << n)
                                if w.bit_count() > 2 * degree))
                checked += 1
                odd += bool(mask & 7)
                nonzero += bool(expected)
    print(f"Sections 6 and 10. Phase identities: {checked}, odd diagonals: {odd}, "
          f"nonzero top forms: {nonzero}.")


def span(values):
    result = {0}
    for v in values:
        result |= {a ^ v for a in result}
    return result


def peelable(indices):
    pending = list(indices)
    while pending:
        for i in pending:
            other = 0
            for j in pending:
                if i != j:
                    other |= j
            if (i & other).bit_count() < 3:
                pending.remove(i)
                break
        else:
            return False
    return True


def peeling():
    # Complete quadratic on four inputs, h = 3. All distinct three-row hosts
    # from eight positions, ignoring order because the polynomial is symmetric.
    blocks = masks(8, 4)
    form = {s: [p for p in masks(8, 2) if p & s == p] for s in blocks}
    words = {s: sum(1 << p for p in form[s]) for s in blocks}
    diagonal = {s: gamma(form[s]) for s in blocks}
    cross = {(s, t): mul(form[s], form[t]) for s, t in combinations(blocks, 2)}
    total = used = unchecked = 0
    for triple in combinations(blocks, 3):
        total += 1
        valid = peelable(triple)
        for i in triple:
            j, k = (u for u in triple if u != i)
            valid &= all(v & ~words[i] for v in (words[j], words[k], words[j] ^ words[k]))
        diag = span(diagonal[i] for i in triple)
        all_terms = span(cross[a] for a in combinations(triple, 2))
        independent = len(all_terms) == 8 and diag & all_terms == {0}
        if valid:
            require(independent)
            used += 1
        elif not independent:
            unchecked += 1
    require(0 < used < total and unchecked > 0)
    print(f"Section 10. Three-row hosts: {total}, satisfying both conditions: {used}.")
    print(f"  Hosts with a nonzero pair relation modulo the diagonals: {unchecked}.")
    f = [bits((0, 1)), bits((2, 3))]
    g = [bits((0, 1)), bits((2, 4))]
    require(mul(f, g) == gamma(f) ^ gamma(g) != 0)
    print("  Distinct-row control: fg = gamma(f) + gamma(g) is nonzero.")


def independent(columns):
    pivots = {}
    for value in columns:
        while value:
            i = value.bit_length() - 1
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
        else:
            return False
    return True


def kernel_directions(n, constraints):
    rows = list(constraints)
    pivots = []
    for j in range(n):
        pos = len(pivots)
        where = next((i for i in range(pos, len(rows)) if rows[i] >> j & 1), None)
        if where is None:
            continue
        rows[pos], rows[where] = rows[where], rows[pos]
        for i in range(len(rows)):
            if i != pos and rows[i] >> j & 1:
                rows[i] ^= rows[pos]
        pivots.append(j)
    require(len(pivots) == len(rows))
    return [(1 << j) | bits(p for p, row in zip(pivots, rows) if row >> j & 1)
            for j in range(n) if j not in pivots]


def visibility():
    # A repeated product has two endpoint slots followed by two triples.
    # A pin unit has one triple and a possible centre. Glue two units in
    # every possible single slot and try each candidate extra edge.
    repeated = [(8, 0b11111100, True), (8, 0b11111111, True)]
    pinned = [(4, 0b1110, False), (4, 0b1111, False)]
    count = 0
    for na, ra, _ in repeated:
        for nb, rb, forced in repeated + pinned:
            for a in range(na):
                for b in range(nb):
                    n = na + nb - 1
                    slots = list(range(na, n))
                    slots.insert(b, a)
                    rows = [ra, bits(x for j, x in enumerate(slots) if rb >> j & 1)]
                    k = kernel_directions(n, rows)
                    require(all(not ((r & x).bit_count() & 1) for r in rows for x in k))
                    coord = [bits(j for j, x in enumerate(k) if x >> i & 1)
                             for i in range(n)]

                    def restriction(edge):
                        u, v = map(coord.__getitem__, edge)
                        return sum(((v if u >> j & 1 else 0) ^ (u if v >> j & 1 else 0))
                                   << (j * len(k)) for j in range(len(k)))

                    fixed = [(0, 1)] + ([tuple(sorted(slots[:2]))] if forced else [])
                    columns = list(map(restriction, fixed))
                    for pair in combinations(range(n), 2):
                        if pair not in fixed:
                            require(independent(columns + [restriction(pair)]))
                            count += 1
    print(f"Section 18. Two units with an extra internal edge: {count} restrictions.")


def equal_parameters():
    for r in (1, 4):
        n = 4 + 2*r

        def value(x):
            return ((x & 15).bit_count() + sum((x >> (4 + 2*i) & 3) == 3
                                                for i in range(r))) % 2

        spectrum = walsh((-1)**value(x) for x in range(1 << n))
        tau = min(v.bit_count() for v, coef in enumerate(spectrum) if coef)
        w = Fraction(spectrum[15], 1 << n)
        require(tau == 4 and w == Fraction(1, 1 << r))
        print(f"Section 19. Products: {r}, least Walsh weight: {tau}, "
              f"coefficient at the parity slots: {w}.")


if __name__ == "__main__":
    sharp_family()
    phase_coefficients()
    peeling()
    visibility()
    equal_parameters()
