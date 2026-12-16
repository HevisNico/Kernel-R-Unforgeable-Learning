"""Finite checks for path.tex. Python 3.10+ and check_setup.py in this directory.

The small permutation exercises the path rules at toy dimensions. It gives
the dependence penalty priority because the asymptotic budgets do not fit.
"""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial
from random import Random

from check_setup import solutions


def dot(x, y):
    return (x & y).bit_count() & 1


def labels():
    valid = 0
    for table in product(range(4), repeat=8):
        hist = Counter(table)
        pairs = sum(comb(x, 2) for x in hist.values())
        twice_z = 2 * pairs - F(8 * 7, 4)
        assert sum((hist[x] - 2)**2 for x in range(4)) == 6 + twice_z
        fixed = [i >> 1 for i in table if i & 1]
        if max(Counter(fixed).values(), default=0) > 4:
            continue
        rest = iter([s for s in (0, 1) for _ in range(4 - fixed.count(s))])
        final = tuple(i >> 1 if i & 1 else next(rest) for i in table)
        assert final.count(0) == final.count(1) == 4
        valid += 1
    print(f"All 65536 label tables satisfy the collision identity, {valid} balanced repairs.")


def window_counts(width, eqs, row, goal, later):
    """Conditional first and second moments for a single affine cell.

    The partial row consists of coefficient bits in increasing coordinate
    order, with offset last. All untouched rows have uniform offsets.
    """
    prefix = sum(x << i for i, x in enumerate(row))
    unknown = ((1 << (width+1)) - 1) ^ ((1 << len(row)) - 1)
    result = []
    for arity in (1, 2):
        full = width * arity
        original = [(mask << (j*width), rhs) for j in range(arity) for mask, rhs in eqs]
        total = F()
        for lam in range(1 << arity):
            # Conditions on the coordinates in the linear combination.
            constraints = original[:]
            signmask = 0
            signflip = 0
            if lam.bit_count() & 1:
                if unknown >> width:
                    continue
                signflip = goal ^ (prefix >> width)
            for i in range(width):
                mask = sum(1 << (i+j*width) for j in range(arity) if lam >> j & 1)
                if unknown >> i & 1:
                    constraints.append((mask, 0))
                if prefix >> i & 1:
                    signmask ^= mask

            def signed(extra):
                return (solutions(full, constraints + extra + [(signmask, signflip)])
                        - solutions(full, constraints + extra + [(signmask, 1-signflip)]))

            first = signed([])
            if arity == 1:
                total += F(first, 1 << (1+later))
            else:
                diagonal = signed([((1 << i) | (1 << (i+width)), 0) for i in range(width)])
                total += F(diagonal, 1 << (2+later)) + F(first-diagonal, 1 << (2+2*later))
        result.append(total)
    return tuple(result)


def conditional_moments():
    width = 3
    rng = Random(94)
    cases = 0
    for eqs in ([], [(1, 0)], [(6, 1)], [(1, 1), (6, 1)], [(0, 1)]):
        cell = [x for x in range(1 << width) if all(dot(m, x) == b for m, b in eqs)]
        for t in range(width+2):
            for row in product((0, 1), repeat=t):
                goal = rng.randrange(2)
                for later in (0, 1):
                    bits = width+1-t + later*(width+1)
                    counts = []
                    for tail in product((0, 1), repeat=bits):
                        word = row+tail
                        rows = [sum(word[i+j] << j for j in range(width+1))
                                for i in range(0, len(word), width+1)]
                        counts.append(sum(all(dot(x | (1 << width), r) == (goal if i == 0 else 0)
                                              for i, r in enumerate(rows)) for x in cell))
                    expected = tuple(F(sum(z**a for z in counts), 1 << bits) for a in (1, 2))
                    assert window_counts(width, eqs, row, goal, later) == expected
                    cases += 1
    print(f"Both partially fixed row moments match enumeration in {cases} cases.")


def kernel_factor(width, basis, past, current, remaining):
    """Compute (3) on a direction using an explicit list of its vectors."""
    fixed = sum(x << i for i, x in enumerate(current[:width]))
    known = (1 << min(width, len(current))) - 1
    survivors = F(0)
    for v in basis:
        if not any(dot(r, v) for r in past):
            p = F(1, 2) if v & ~known else 1-dot(fixed, v)
            survivors += F(p, 1 << (remaining if v else 0))
    return survivors * F(1 << (len(past)+1+remaining), len(basis))


def rank_checks():
    cases = 0
    width = 3
    for direction in ([0], [0, 5], [0, 1, 6, 7], list(range(8))):
        for past in ((), (3,)):
            for cut in range(4):
                for current in product((0, 1), repeat=cut):
                    counts = []
                    for suffix in product((0, 1), repeat=3-cut):
                        r = sum(b << i for i, b in enumerate(current+suffix))
                        for final in range(8):
                            images = {tuple(dot(v, w) for w in past+(r, final)) for v in direction}
                            counts.append(F(1 << (len(past)+2), len(images)))
                    assert kernel_factor(width, direction, past, current, 1) == sum(counts)/len(counts)
                    cases += 1
    print(f"Conditional rank factors agree in {cases} cases.")


def finish(points):
    """Greedy bijection to four suffixes, with targets of two different lengths."""
    tests = []
    for length in (1, 2):
        for y in range(1 << length):
            for coord in range(5):
                group = frozenset(x for x in points if x >> coord & 1)
                tests.append((group, length, y, int(len(group) >= 3 and length == 1)))

    def expected(prefix):
        remaining = set(range(4)) - set(prefix)
        rest = points[len(prefix):]
        total = F()
        for group, length, y, minimum in tests:
            assigned = sum(x in group and v >> (2-length) == y
                           for x, v in zip(points, prefix))
            draws = sum(v >> (2-length) == y for v in remaining)
            marked = len(set(rest) & group)
            good = sum(comb(marked, i)*comb(len(rest)-marked, draws-i)
                       for i in range(draws+1) if i+assigned < minimum)
            total += F(good, comb(len(rest), draws))
        return total

    def flags(perm):
        return sum(sum(x in group and v >> (2-length) == y
                       for x, v in zip(points, perm)) < minimum
                   for group, length, y, minimum in tests)

    path = ()
    while len(path) < 4:
        options = []
        for v in sorted(set(range(4))-set(path)):
            child = path+(v,)
            score = expected(child)
            rest = set(range(4))-set(child)
            assert score == F(sum(flags(child+tail) for tail in permutations(rest)),
                              factorial(len(rest)))
            options.append((score, v))
        assert sum(x for x, _ in options)/len(options) == expected(path)
        path += (min(options)[1],)
    assert flags(path) == 0
    return dict(zip(points, path))

def permutation():
    """Path selection for a five-bit cube. Counts use small nonasymptotic tests."""
    def source(s, t):
        return t | ((s ^ int(t & 3 == 3)) << 4)

    def fibre(rows, z, s):
        return [t for t in range(16)
                if tuple(dot(r, 16+t) for r in rows[s]) == z]

    @cache
    def choose(rows, z):
        j = len(z)
        tests = []
        # Keep the cap and means from the introduction node, even after
        # descending in the tree. Recompute them from the path.
        for q in range(j+1, min(3, j+2)+1):
            start = max(0, q-2)
            for goal in product((0, 1), repeat=q-j):
                for i in range(5):
                    address = (i, (i+1) % 5, (i+2) % 5)[:4-q]
                    pools = []
                    for s in range(2):
                        early = [t for t in fibre(tuple(w[:start] for w in rows), z[:start], s)
                                 if not any((source(s, t) >> bit) & 1 for bit in address)]
                        early = sorted(early, key=lambda t: source(s, t))[:2 << (q-start)]
                        now = set(early) & set(fibre(rows, z, s))
                        pools.append((now, F(len(early), 1 << (q-start))))
                    tests.append((goal, pools))

        # Fixing a row leaves fresh affine rows on the requested path. Two
        # distinct points hit the remaining bits independently.
        def factors(s, r):
            vals = []
            space = {0}
            for prev in rows[s]:
                space |= {v ^ (prev & 15) for v in space}
            dep = int((r & 15) in space)
            if j == 0:
                for direction in ([0, 1, 2, 3], [0, 4, 8, 12]):
                    vals.append(kernel_factor(4, direction, (), tuple(r >> i & 1 for i in range(5)), 0))
            for goal, pools in tests:
                points, nu = pools[s]
                count = sum(dot(16+x, r) == goal[0] for x in points)
                p = F(1, 1 << (len(goal)-1))
                avg = (nu - count*p)/2
                vals.append(1+avg+avg**2 + count*p*(1-p)/4)
            return dep, vals

        values = [[factors(s, r) for r in range(32)] for s in range(2)]

        @cache
        def pool(s, prefix):
            data = [v for i, v in enumerate(values[s])
                    if all((i >> j) & 1 == b for j, b in enumerate(prefix))]
            return (F(sum(a for a, _ in data), len(data)),
                    [sum(col)/len(data) for col in zip(*(v for _, v in data))])

        def cost(prefix):
            d0, a = pool(0, prefix[:5])
            d1, b = pool(1, prefix[5:])
            return 100000*(d0+d1) + sum(x*y for x, y in zip(a, b))

        bits = ()
        while len(bits) < 10:
            children = [cost(bits+(x,)) for x in range(2)]
            assert sum(children)/2 == cost(bits)
            bits += (int(children[1] < children[0]),)
        assert cost(bits) < 100000
        return tuple(rows[s]+(sum(bits[5*s+i] << i for i in range(5)),) for s in range(2))

    @cache
    def leaf(rows, z):
        points = tuple(sorted(source(s, t) for s in range(2) for t in fibre(rows, z, s)))
        assert len(points) == 4
        return finish(points)

    def forward(x):
        rows, z = ((), ()), ()
        t = x & 15
        s = (x >> 4) ^ int(t & 3 == 3)
        for _ in range(3):
            rows = choose(rows, z)
            z += (dot(rows[s][-1], t+16),)
        return sum(b << (4-i) for i, b in enumerate(z)) | leaf(rows, z)[x]

    def inverse(y):
        rows, z = ((), ()), ()
        for i in range(3):
            rows = choose(rows, z)
            z += ((y >> (4-i)) & 1,)
        return next(x for x, v in leaf(rows, z).items() if v == y & 3)

    perm = [forward(x) for x in range(32)]
    assert sorted(perm) == list(range(32))
    assert choose.cache_info().currsize == 7 and leaf.cache_info().currsize == 8
    choose.cache_clear()
    leaf.cache_clear()
    assert all(inverse(y) == x for x, y in enumerate(perm))
    for width in range(6):
        assert set(Counter(y >> (5-width) for y in perm).values()) == {1 << (5-width)}
    print("All 32 path inversions, 6 prefix lengths and 8 final fibre assignments verified.")

    # Compute worst conditional advantages by optimizing all query orders.
    gaps = []
    for reads, width in enumerate((5, 3, 2, 1, 1, 0)):
        by_label = []
        for y in range(1 << width):
            @cache
            def optimum(mask, value):
                if mask.bit_count() == reads:
                    hits = sum((x & mask) == value and v >> (5-width) == y
                               for x, v in enumerate(perm))
                    return max(0, (hits << width) - (32 >> reads))
                return max(optimum(mask | b, value) + optimum(mask | b, value | b)
                           for b in (1, 2, 4, 8, 16) if not mask & b)
            by_label.append(F(optimum(0, 0), 32))
        gaps.append(max(by_label))
    assert gaps[0] == gaps[-1] == 0
    print("Toy worst conditional gaps at depths 0 through 5 = " + ", ".join(map(str, gaps)))


def converse():
    """Check the tensor rank inequality by rational elimination."""
    from math import prod
    rng = Random(94)
    cases = 0
    for size in (3, 5, 7, 9):
        for weight in (1, 2):
            rows = [rng.randrange(256) for _ in range(size)]
            masks = [sum(1 << i for i in p) for p in combinations(range(8), weight)]
            count = len(masks)
            vectors = [[1-2*dot(mask, x) for x in rows] for mask in masks]
            for power in (1, 2, 3):
                gram = [[F(sum(a*b for a, b in zip(u, v)), size)**power for u in vectors]
                        for v in vectors]
                frob = sum(prod((x, x)) for row in gram for x in row)
                pivots = {}
                for row in gram:
                    for i in range(count):
                        if not row[i]:
                            continue
                        if i not in pivots:
                            pivots[i] = [x/row[i] for x in row]
                            break
                        row = [x-row[i]*z for x, z in zip(row, pivots[i])]
                assert count**2 <= frob*len(pivots)
                assert len(pivots) <= comb(size+power-1, power)
                cases += 1
    print(f"Both rank inequalities hold for {cases} parity Gram matrices.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    labels()
    conditional_moments()
    rank_checks()
    permutation()
    converse()
