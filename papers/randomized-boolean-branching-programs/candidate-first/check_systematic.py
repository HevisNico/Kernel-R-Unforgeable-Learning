"""Finite checks for Systematic generators for adaptive reads. Python 3.10+."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product


def apply(rows, x):
    return sum(((x & m).bit_count() & 1) << i for i, m in enumerate(rows))


def rank(rows):
    pivots = {}
    for value in rows:
        while value:
            i = value.bit_length()
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    return len(pivots)


def corrections():
    trials = tight = exact = drops = 0
    for m, n, size in [(2, 3, 2), (3, 2, 2), (2, 2, 1)]:
        for old in product(range(1 << n), repeat=m):
            trans = tuple(apply(old, 1 << j) for j in range(n))
            r = rank(old)
            for left in product(range(1 << m), repeat=size):
                lam = rank(trans + left) - r
                for right in product(range(1 << n), repeat=size):
                    rho = rank(old + right) - r
                    new = list(old)
                    for u, v in zip(left, right):
                        for i in range(m):
                            if u >> i & 1:
                                new[i] ^= v
                    s = rank(new)
                    assert s >= r + lam + rho - size
                    tight += s == r + lam + rho - size
                    drops += s < r
                    if sorted((lam, rho)) == [min(n, m)-r, size]:
                        assert s == min(n, m)
                        exact += 1
                    trials += 1
    assert drops and tight and exact
    states = 0
    for size in range(1, 513):
        lower = (3 * size + 3) // 4
        for t in range(3 * size // 2 + 1):
            bound = t + size - 2 * min(t, lower)
            assert 0 <= bound <= size and 2 * bound <= 3 * lower
            states += 1
    print(f"Rank updates: {trials}, tight: {tight}, drops: {drops}, "
          f"exact cases: {exact}, scale states: {states}")


def masks(n, size):
    return [sum(1 << i for i in indices) for indices in combinations(range(n), size)]


def seed_growth():
    # The first syndrome selects a two-row projection of a larger sketch.
    # Check all independent systems on the output and all fixed B faces.
    first = (0b010111, 0b111000)
    projections = [(3, 36), (12, 17), (25, 34), (11, 52)]
    matrices = [(7, 42, 18), (49, 12, 38), (20, 33, 54), (17, 9, 14)]
    states = bounds = strong = first_pass = 0
    for j in range(3):
        for equations in combinations(range(1, 8), j):
            if rank(equations) != j:
                continue
            for fixed in masks(6, 2-j):
                for val in range(64):
                    if val & ~fixed:
                        continue
                    face = [b for b in range(64) if b & fixed == val]
                    mass = Counter()
                    guaranteed = 0
                    for y in {apply(first, b) for b in face}:
                        cells = [[] for _ in range(4)]
                        for b in face:
                            if apply(first, b) == y:
                                cells[apply(projections[y], b)].append(b)
                        good = all(cells)
                        if good:
                            assert len({len(c) for c in cells}) == 1
                            first_pass += 1
                        directions = set()
                        for z, cell in enumerate(cells):
                            if not cell:
                                continue
                            directions.add(tuple(sorted(x ^ cell[0] for x in cell)))
                            laws = Counter(apply(equations, apply(matrices[z], x))
                                           for x in cell)
                            mass.update(laws)
                            states += 1
                            if good and len(laws) == 1 << j:
                                assert len(set(laws.values())) == 1
                                guaranteed += len(cell) >> j
                        assert len(directions) == 1
                    for target in range(1 << j):
                        assert mass[target] >= guaranteed
                        strong += guaranteed > 0
                        bounds += 1
    assert strong and first_pass
    print(f"Seed cells: {states}, uniform first projections: {first_pass}, "
          f"answer bounds: {bounds}, positive: {strong}")


def multiply(x, y, modulus):
    answer = 0
    high = 1 << (modulus.bit_length()-1)
    while y:
        if y & 1:
            answer ^= x
        x <<= 1
        if x & high:
            x ^= modulus
        y >>= 1
    return answer


def cubic():
    pairs = faces = 0
    for degree, modulus in enumerate([7, 11, 19, 37, 67, 131, 283], 2):
        def column(x):
            square = multiply(x, x, modulus)
            return x | (multiply(square, x, modulus) << degree)

        columns = [column(x) for x in range(1, 1 << degree)]
        sums = Counter(x ^ y for x, y in combinations(columns, 2))
        assert max(sums.values()) == 1 and not (set(columns) & sums.keys())
        pairs += len(sums)
        short = columns[:12]
        for j in range(len(short)+1):
            for subset in combinations(short, j):
                assert 1 + j + j*(j-1)//2 <= 1 << rank(subset)
                faces += 1
    print(f"Distinct cubic pairs across fields: {pairs}, support bounds: {faces}")


def envelope():
    # 3 A bits, 4 B bits, h=1, d=3, cut after two reads.
    # A tiny fixed syndrome permits both trivial and nontrivial quotients.
    # No asymptotic error guarantee is assumed.
    H = (15,)
    words = range(16)
    shifts = range(4)
    examples = transfers = proper = caps = missing = 0
    for seed in range(12):
        L = [[(seed * x + 7 * s + x**2) % 16 for x in (3, 5, 6)]
             for s in range(2)]
        G = [[(x + seed * s + seed) % 4 for x in (1, 2, 3)]
             for s in range(2)]

        def out(b, z):
            s = apply(H, b)
            return apply(L[s], b) ^ apply(G[s], z)

        def onto(mask, fixed, s):
            space = [b for b in words if not (b & fixed) and not apply(H, b)]
            rows = {apply(L[s], b) & mask for b in space}
            extra = {apply(G[s], z) & mask for z in shifts}
            return len({x ^ y for x in rows for y in extra}) == 1 << mask.bit_count()

        def enough(mask, s):
            size = len({apply(G[s], z) & mask for z in shifts})
            return size >= 1 << min(1, mask.bit_count())

        def passes(mask, fixed, s):
            return enough(mask, s) and onto(mask, fixed, s)

        for prefix in masks(7, 2):
            A, B = prefix & 7, prefix >> 3
            good = [passes(A, B, s) for s in range(2)]
            for answer in range(128):
                if answer & ~prefix:
                    continue
                rows = [(b, z, out(b, z) | b << 3) for b in words for z in shifts
                        if good[apply(H, b)] and (out(b, z) | b << 3) & prefix == answer]
                assert len(rows) <= (1 << 2) * len(shifts)
                counts = Counter(b for b, z, row in rows)
                assert max(counts.values(), default=0) <= len(shifts) >> min(A.bit_count(), 1)
                caps += 1
                for bit in masks(7, 1):
                    if bit & prefix:
                        continue
                    leaf = prefix | bit
                    S, fixed = leaf & 7, leaf >> 3
                    for y in (answer, answer | bit):
                        lower = 0
                        for s in range(2):
                            if not passes(S, fixed, s):
                                continue
                            # A new row can supply the entire rank. Equation (3)
                            # separately requires rank on the prefix rows.
                            assert onto(A, B, s)
                            if not enough(A, s):
                                missing += 1
                                continue
                            assert good[s]
                            transfers += 1
                            proper += len({apply(G[s], z) & S for z in shifts}) < 1 << S.bit_count()
                            lower += sum(apply(H, b) == s and b & fixed == y >> 3
                                         for b in words) * len(shifts)
                        observed = sum(row & leaf == y for b, z, row in rows)
                        assert observed * (1 << S.bit_count()) >= lower
                        examples += 1
    assert proper and missing
    print(f"Prefix caps: {caps}, leaf lower bounds: {examples}, "
          f"rank transfers: {transfers}, nonzero quotients: {proper}, filtered by prefix rank: {missing}")


def dropped_mass():
    # At every possible partial assignment a tree can choose its next bit.
    # Count how many reply strings can lead to any of the marked assignments.
    n, cut = 6, 3
    total = strict = 0
    for seed in range(1, 129):
        bad = {(mask, x) for mask in masks(n, cut) for x in range(1 << n)
               if not x & ~mask and ((x + mask * 191 + seed) * (seed + x) % 149) < 7}

        @lru_cache(None)
        def visit(mask, x):
            if mask.bit_count() == cut:
                return int((mask, x) in bad)
            return max(visit(mask | bit, x) + visit(mask | bit, x | bit)
                       for bit in masks(n, 1) if not bit & mask)

        best = visit(0, 0)
        assert best <= min(1 << cut, len(bad))
        strict += best < len(bad)
        total += best
        visit.cache_clear()
    assert strict
    print(f"Adaptive prefix optima: 128, reached bad paths: {total}, strict bounds: {strict}")


def slots():
    # Four seeds, two slots, two list entries per seed, cap M=1 per slot.
    # Enumerate arbitrary index sets, including multiple hits for the same b.
    tests = choices = forests = 0
    for names in product(range(4), repeat=4):
        centers = {}
        edges = []
        for i, value in enumerate(names):
            if value in centers:
                edges.append((1 << centers[value]) | (1 << i))
            else:
                centers[value] = i
        assert rank(edges) == len(edges) == 4 - len(set(names))
        forests += 1
    for assignment in product(range(2), repeat=4):
        for table in product(range(4), repeat=4):
            groups = [[(b, i) for b in range(4) if assignment[b] == s
                       for i in range(2) if table[b] >> i & 1] for s in range(2)]
            weights = list(map(len, groups))
            excess = max(sum(weights[i]-2 for i in range(2) if mask >> i & 1)
                         for mask in range(4))
            keep = set(groups[0][:2] + groups[1][:2])
            assert len(keep) == sum(weights) - excess
            avg = 0
            for index in product(range(2), repeat=4):
                hits = sum((b, index[b]) in keep for b in range(4))
                assert hits <= sum(table[b] >> index[b] & 1 for b in range(4))
                avg += hits
                choices += 1
            assert avg == len(keep) * 8
            tests += 1
    print(f"Identifier forests: {forests}, capped lists: {tests}, selections: {choices}")


def translated_lists():
    # Test the separation step over GF(16), with 2n=6 and leading degree 7.
    F = range(16)
    mul = [[multiply(x, y, 19) for y in F] for x in F]
    inv = [0] + [mul[x].index(1) for x in range(1, 16)]

    def poly(label, x):
        y = 1
        for degree in reversed(range(7)):
            y = mul[y][x] ^ ((label >> degree) & 1)
        return y

    values = [[poly(label, x) for x in F] for label in range(64)]
    profiles = {tuple(row[x ^ shift] for x in F) for row in values for shift in F}
    assert len(profiles) == 64 * 16
    pairs = roots = 0
    for a, b in combinations(values, 2):
        for delta in F:
            count = sum(a[x] == b[x ^ delta] for x in F)
            assert count <= 7
            roots = max(roots, count)
            pairs += 1

    # Theta=8 has trace one. Test the coefficient of the last block.
    reciprocals = {}
    for e in range(1, 16):
        den = [mul[x][x] ^ mul[e][x] ^ mul[8][mul[e][e]] for x in F]
        assert 0 not in den
        reciprocals[e] = [inv[t] for t in den]
    tests = 0
    for a, b in combinations(reciprocals.values(), 2):
        for shift in F:
            for c in range(1, 16):
                assert sum(a[x] == mul[c][b[x ^ shift]] for x in F) <= 2
                tests += 1

    nested = 0
    for origin in product(F, repeat=3):
        for offset in range(4):
            def index(step, i, width):
                e = values[(offset << 2) | i][origin[0] ^ step ^ offset]
                if not e:
                    return 0
                x = origin[1] ^ offset ^ step
                y = origin[2] ^ mul[offset][step + 1]
                return mul[reciprocals[e][x]][y] & ((1 << width) - 1)

            sequence = (4, 2, 1)
            tab = list(F)
            for s, width in enumerate(sequence):
                tab = [tab[index(s, i, width)] for i in range(1 << (width // 2))]
            j = 0
            for s in reversed(range(len(sequence))):
                j = index(s, j, sequence[s])
            assert tab == [j]
            nested += 1
    print(f"Translated profiles: {len(profiles)}, comparisons: {pairs}, "
          f"max roots: {roots}, reciprocal tests: {tests}, nested selections: {nested}")


def relative_paths():
    # Translate B replies in all two-step continuations below two fixed reads.
    # A has three bits and B five. The four decision counts suffice for all labels.
    fibre = [(b * (b + 3) // 2 % 8) | (b << 3) for b in range(32)]
    checked = 0
    choices = masks(8, 1)
    for fixed in masks(8, 2):
        free = [x for x in choices if not x & fixed]
        for origin in range(32):
            shift = origin << 3
            for a in range(8):
                if a & ~(fixed & 7):
                    continue
                reply = (shift & fixed) | a
                rows = [x for x in fibre if x & fixed == reply]
                moved = [fibre[origin ^ v] ^ shift for v in range(32)
                         if not (v << 3) & fixed and fibre[origin ^ v] & fixed & 7 == a]
                for root in free:
                    follow = [i for i in free if i != root]
                    for left, right in product(follow, repeat=2):
                        second = (left, right)
                        hits = [0] * 4
                        for x in rows:
                            first = int(bool(x & root))
                            hits[2*first + bool(x & second[first])] += 1
                        for x in moved:
                            first = int(bool(x & root) ^ bool(shift & root))
                            bit = second[first]
                            hits[2*first + (bool(x & bit) ^ bool(shift & bit))] -= 1
                        assert hits == [0] * 4
                        checked += 1
    print(f"Relative continuation counts: {checked}, labelled tests: {16 * checked}")


if __name__ == "__main__":
    corrections()
    seed_growth()
    cubic()
    envelope()
    dropped_mass()
    slots()
    translated_lists()
    relative_paths()
