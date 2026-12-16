"""Exact finite checks for translate.tex, using Python 3.10+.

These examples exercise the identities. They do not implement the
asymptotic extractors or certify the security of the constructions.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb

from check_choices import gf8_mul
from check_rank import basis, dot, ev, on, rank, spaces, span
from check_walk import neighbour


def translations():
    """Two label-dependent bases and a genuinely adaptive two-read suffix."""
    def decode(z, v, u, w):
        low = w | (u << 1) | (v << 3)
        if z & 1:
            low = (low >> 1) | ((low & 1) << 5)
        return low | ((z ^ ev((45, 54), low)) << 6)

    def coordinates(x):
        low = x & 63
        z = (x >> 6) ^ ev((45, 54), low)
        if z & 1:
            low = ((low & 31) << 1) | (low >> 5)
        return z, low >> 3, (low >> 1) & 3, low & 1

    matrices = ((1, 2, 4), (5, 6, 4), (3, 5, 1), (6, 1, 4))
    inverses = [{ev(rows, v): v for v in range(8)} for rows in matrices]
    assert all(len(table) == 8 for table in inverses)

    def encode(x, mode, advice, frozen=None):
        z, v, u, w = coordinates(x)
        group = z >> 1
        q = ev((1 | group, 2 | (z & 1)), u)
        t = (z << 2) | u
        if mode == 'R':
            g = dot(t, (11, 6)[group])
            return v ^ inverses[z][q | (g << 2)]
        y0 = (v & 3) ^ q
        # A toy nonlinear selector. It need not be a strong extractor.
        src = (y0 if frozen is None else frozen) | (advice << 2)
        vertex = ((src * src + 3 * src + 7 * group) >> 1) & 15
        return y0 | (((v >> 2) ^ dot(t, vertex)) << 2)

    def inverse(y, z, u, w, mode, advice):
        t = decode(z, 0, u, w)
        return decode(z, y ^ encode(t, mode, advice, y & 3), u, w)

    def suffix(x, add, positions):
        # The second address uses the first answer before translation.
        a, b, c = positions
        first = dot(x, a) ^ dot(add, a)
        pos = (b, c)[first]
        return first, dot(x, pos) ^ dot(add, pos)

    inputs = range(256)
    trials = shifts = hist = changed = 0
    for mode, advice in [('R', 0), ('T', 0), ('T', 1)]:
        fibres = Counter()
        for x in inputs:
            z, v, u, w = coordinates(x)
            y = encode(x, mode, advice)
            assert decode(z, v, u, w) == x
            assert inverse(y, z, u, w, mode, advice) == x
            fibres[y] += 1
            for target, bit in product(range(8), range(2)):
                add = decode(z & 1, target, 0, bit) ^ decode(z & 1, 0, 0, 0)
                hit = encode(x ^ add, mode, advice, target & 3) == 0
                assert (y == target) == hit
                if mode == 'R':
                    assert encode(x ^ add, mode, advice) == y ^ target
                elif hit and encode(x ^ add, mode, advice) != 0:
                    changed += 1
                shifts += 1
            trials += 1
        assert fibres == Counter({y: 32 for y in range(8)})

        for j, J in product(range(2), combinations(range(8), 3)):
            mask = sum(1 << i for i in J)
            code = decode(j, 0, 0, 1) ^ decode(j, 0, 0, 0)
            if not (code & mask):
                continue
            free = [1 << i for i in range(8) if not (mask >> i) & 1]
            raw = [x for x in inputs if coordinates(x)[0] & 1 == j]
            real = Counter()
            rep = Counter()
            for x in raw:
                y = encode(x, mode, advice)
                real[x & mask, y, coordinates(x)[0] >> 1, suffix(x, 0, free[:3])] += 1
            for a, target in product(span([1 << i for i in J]), range(8)):
                add = decode(j, target, 0, 0) ^ decode(j, 0, 0, 0)
                if (a ^ add) & (code & mask & -(code & mask)):
                    add ^= code
                prefix = (a ^ add) & mask
                for x in raw:
                    if x & mask == prefix and encode(x, mode, advice, target & 3) == 0:
                        rep[a, target, coordinates(x)[0] >> 1, suffix(x, add, free[:3])] += 1
                hist += 2
            assert real == rep
    assert changed
    print(f"Permutations: {trials} inversions, {shifts} shifts, {hist} group histograms")
    print(f"Freezing matters: {changed} translated hits lost without freezing")


def systematic():
    """All four-spaces in five bits, a three-bit header and two added rows."""
    cases = failed = total = 0
    for V in spaces(5, 4):
        for old in range(1, 32):
            if not old & 7 or not on([old], V):
                continue
            comp = [old & 7]
            for bit in (1, 2, 4):
                if rank(comp + [bit]) > len(comp):
                    comp.append(bit)
            residual = [x for x in V if not dot(x, old)]
            l = rank(x for x in residual if x < 8)
            fails = 0
            for a, b in product(range(4), repeat=2):
                rows = (old, comp[1] | (a << 3), comp[2] | (b << 3))
                assert on(rows, (1, 2, 4)) == 3
                fails += on(rows, V) < 3
                total += 1
            assert F(fails, 16) <= F((1 << (2-l)) - 1, 1 << (3-l))
            failed += fails
            cases += 1
    assert 0 < failed < total
    print(f"Rank completion: {cases} cases, {total} matrices, {failed} rank failures")


def repeated():
    """Root-bound and variance estimates with incompatible repeated requests."""
    masks = [(0, 0), (0, 1), (1, 2), (3, 1), (3, 2), (3, 3), (6, 2)]
    vertices = list(product(range(8), repeat=3))

    def hash_value(t, a, b, c):
        s = 0
        for bit in (2, 1, 0):
            s = gf8_mul(s, a) ^ ((t >> bit) & 1)
        return (gf8_mul(s, b) ^ c) & 3

    tables = [tuple(hash_value(t, *v) == y for t, y in masks) for v in vertices]
    for i, j in combinations(range(len(masks)), 2):
        prob = F(sum(row[i] and row[j] for row in tables), len(vertices))
        if masks[i][0] == masks[j][0]:
            assert prob == 0
        else:
            assert prob <= F(1, 16) + F(2, 8 * 4)
    for subset in range(1, 1 << len(masks)):
        hits = [sum(row[i] for i in range(len(row)) if subset >> i & 1)
                for row in tables]
        nu = F(subset.bit_count(), 4)
        assert sum(hits) == nu * len(hits)
        var = F(sum(h*h for h in hits), len(hits)) - nu*nu
        assert var <= nu + nu*nu * F(2 * 4, 8)
    print(f"Repeated arguments: {len(vertices)} vertices, {subset} nonempty lists")

def walk():
    """Compare bisection and direct counts at every partial start or step."""
    widths = (2, 4, 4)
    bad = ({0, 3}, {1}, {2, 3})
    states = list(product(range(4), range(3)))

    def step(state, i, word):
        v, hits = state
        if not i:
            v = word
        else:
            x, y = neighbour(v & 1, v >> 1, word, 2)
            v = x + 2*y
        return v, min(2, hits + int(v in bad[i]))

    brute = Counter()
    for word in range(1024):
        state = (0, 0)
        for i, value in enumerate((word >> 8, (word >> 4) & 15, word & 15)):
            state = step(state, i, value)
        if state[1] == 2:
            for n in range(11):
                brute[n, word >> (10-n)] += 1

    @cache
    def paths(i, labels, start, end):
        if len(labels) == 1:
            return sum(step(start, i, a) == end for a in labels[0])
        h = len(labels) // 2
        return sum(paths(i, labels[:h], start, mid) *
                   paths(i+h, labels[h:], mid, end) for mid in states)

    trials = 0
    for n in range(11):
        for prefix in range(1 << n):
            bits = format(prefix, f"0{n}b") if n else ""
            labels = []
            for w in widths:
                labels.append(tuple(a for a in range(1 << w)
                                    if format(a, f"0{w}b").startswith(bits[:w])))
                bits = bits[w:]
            value = sum(paths(0, tuple(labels), (0, 0), (v, 2)) for v in range(4))
            assert value == brute[n, prefix]
            trials += 1
    assert 0 < brute[0, 0] < 1024
    print(f"Walk: {trials} prefixes, {brute[0, 0]} flagged words out of 1024")


def extensions():
    """Unordered multisets of K+2 columns, with distinct column indices."""
    count = 0
    for k in range(1, 5):
        for cols in combinations_with_replacement(range(8), k+2):
            def dependent(j):
                return F(sum(rank(t) < j for t in combinations(cols, j)), comb(k+2, j))

            e, z = dependent(k), dependent(k+1)
            assert z*z <= 3*e + F(2, k+1)
            count += 1
    print(f"Extension inequality: {count} multisets over the three-bit space")


def lengths():
    """Check the binomial and advice budgets by integer comparisons."""
    trials = 0
    for n in (31, 64, 127, 256, 511, 1000, 2048):
        for k in range(n+1):
            b = (comb(n, k)-1).bit_length()
            slack = (n+9999)//10000
            s = max(0, b-k+slack)
            assert k+s >= b+slack
            assert (1 << max(0, s+n-slack-1)) <= 3**n
            if 1000*k >= 773*n:
                assert s == 0
            trials += 1
    # Certify H_2(773/1000) < 773/1000 - 1/4000 exactly.
    assert 1000**4000 < (1 << 3091) * 773**3092 * 227**908
    print(f"Lengths: {trials} budgets and the rational 773/1000 cutoff")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the assertions are enabled.")
    translations()
    systematic()
    repeated()
    walk()
    extensions()
    lengths()
