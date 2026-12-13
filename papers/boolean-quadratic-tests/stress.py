"""Exact finite tests for quadratic distinguishers on independent rows.

Run beside check.py with Python 3.10 or later. No external dependencies.
The first three experiments compute their reference answers from truth tables.
"""

from collections import Counter
from itertools import combinations, permutations, product
from random import Random

from check import basis, inverse, mm, pairs, require, rows_cols, transpose


def p5(x):
    a, b, c, d, e = x
    return a ^ b ^ c ^ (d & e)


def finite_host():
    # Coordinates are zero based. Product and XOR of bit vectors act pointwise.
    rows = [(5, 1, 8, 2, 6), (2, 0, 8, 3, 4), (4, 5, 0, 1, 9),
            (3, 7, 1, 8, 9), (5, 6, 3, 7, 0)]
    require(all(len(set(a) & set(b)) == 2 for a, b in combinations(rows, 2)))
    outputs = Counter(tuple(p5([x[i] for i in row]) for row in rows)
                      for x in product(range(2), repeat=10))
    words = list(product(range(2), repeat=5))
    delta = [outputs[w] - 32 for w in words]
    # Invert the density formula of Proposition 13.1 word by word.
    for (a, b, c, d, e), surplus in zip(words, delta):
        u, v, w = a ^ b ^ c, a ^ d ^ e, a ^ b ^ d ^ e
        require(surplus == 4 * (-1) ** u + 4 * (-1) ** v + 2 * (-1) ** w)
    columns = [sum(w[i] << j for j, w in enumerate(words)) for i in range(5)]
    a, b, c, d, e = columns
    q = a ^ b ^ d ^ e ^ (b & (c ^ d ^ e))

    def gap(mask):
        return sum(t for j, t in enumerate(delta) if mask >> j & 1)

    tests = [0]
    for v in columns:
        tests += [t ^ v for t in tests]
    linear = max(abs(gap(t)) for t in tests)
    for u, v in combinations(columns, 2):
        tests += [t ^ (u & v) for t in tests]
    quad = max(abs(gap(t)) for t in tests)
    require(len(set(tests)) == 32768 and q.bit_count() == 16)
    require((linear, quad, gap(q), sum(map(abs, delta))) == (64, 80, -80, 160))
    print("Fixed host: 32768 tests modulo constants, 1024 seeds.")
    print("  Linear gap 64/1024, quadratic gap 80/1024, total variation 80/1024.")


def pair_counts():
    # The second row is a partial injection into row one, then fresh variables.
    for t in range(6):
        hist = Counter()
        for shared in combinations(range(5), t):
            for image in permutations(range(5), t):
                wiring = dict(zip(shared, image))
                fresh = iter(range(5, 10 - t))
                row = [wiring[j] if j in wiring else next(fresh) for j in range(5)]
                counts = Counter((p5(x[:5]), p5([x[j] for j in row]))
                                 for x in product(range(2), repeat=10 - t))
                size = 1 << (10 - t)
                bias = abs(counts[0, 1] + counts[1, 0] - size // 2)
                tv2 = sum(abs(counts[u] - size // 4) for u in product(range(2), repeat=2))
                require(tv2 == 2 * bias)
                if t == 3 and bias:
                    require(set(image) == set(shared) == {0, 1, 2})
                hist[8 * bias // size] += 1
                require(8 * bias % size == 0)
        if t < 3:
            require(set(hist) == {0})
        if t == 3:
            require(hist == {0: 594, 1: 6})
        print(f"P5 shared inputs {t}, counts by 8 times the pair gap: {dict(sorted(hist.items()))}")


def resilient_tables():
    # Every restriction to three free variables has even weight, so all
    # cubic differences vanish. It suffices to enumerate degree <= 2.
    words = list(product(range(2), repeat=5))
    cols = [sum(w[i] << j for j, w in enumerate(words)) for i in range(5)]
    full = (1 << 32) - 1
    masks = [(a if u else full ^ a) & (b if v else full ^ b)
             for a, b in combinations(cols, 2) for u, v in product(range(2), repeat=2)]
    forms = [0]
    for x in [full] + cols + [a & b for a, b in combinations(cols, 2)]:
        forms += [g ^ x for g in forms]
    triples = list(combinations(range(5), 3))
    fibres = {t: [sum(1 << j for j, w in enumerate(words)
                      if tuple(w[i] for i in t) == z)
                  for z in product(range(2), repeat=3)] for t in triples}
    tally = Counter()
    for i, g in enumerate(forms):
        if any((g & mask).bit_count() != 4 for mask in masks):
            continue
        if i < 64:
            tally["affine"] += 1
            continue
        tally["nonlinear"] += 1
        # Conditional sign sums on fibres of size four. Their products,
        # summed over shared inputs, give correlations with denominator 128.
        vals = {t: [4 - 2 * (g & m).bit_count() for m in fibres[t]] for t in triples}
        walsh = {t: sum(x * (-1) ** j.bit_count() for j, x in enumerate(v))
                 for t, v in vals.items()}
        require(any(walsh.values()))
        for s, t in product(triples, repeat=2):
            for perm in REORDERS:
                corr = sum(vals[s][j] * vals[t][k] for j, k in enumerate(perm))
                require(8 * corr == walsh[s] * walsh[t])
                tally["alignments"] += 1
    require(tally == {"affine": 32, "nonlinear": 520, "alignments": 312000})
    print("Five-bit degree <= 2 enumeration: 65536 functions, 32 affine and 520 nonlinear survivors.")
    print("  Exact sign correlations for 312000 three-input alignments verified.")


REORDERS = [[sum(((j >> u) & 1) << i for i, u in enumerate(perm)) for j in range(8)]
            for perm in permutations(range(3))]


def mixed_cut(rng):
    # Ternary addition, one selected output and three arbitrary single-input
    # readers per block. The test can couple every reader to every other side.
    words = list(product(range(3), repeat=3))
    probes = [(words.index((u, u, 0)), words.index((u, 0, 0)),
               words.index((0, u, 0)), 0) for u in (1, 2)]
    d = [[-2, 1], [1, -2]]
    require(len(basis(d, 3)) == 1)  # Deliberate failure of the local hypothesis.
    cases = 0
    for p in (2, 5):
        require(len(basis(d, p)) == 2)
        for _ in range(24):
            def values():
                tab = [[rng.randrange(3) for _ in range(3)] for _ in range(3)]
                rows = []
                for w in words:
                    letters = [sum(w) % 3] + [tab[i][v] for i, v in enumerate(w)]
                    rows.append([int(a == c) for a in letters for c in (1, 2)])
                return [[a - b for a, b in zip(row, rows[0])] for row in rows]

            def blocks(matrix):
                return [[x if i == j else 0 for j in range(2) for x in row]
                        for i in range(2) for row in matrix]

            def readers():
                rows = [values(), values()]
                return [[x if i == j else 0 for j in range(2) for x in row]
                        for i in range(2) for row in rows[i]]

            m = [[rng.randrange(p) for _ in range(16)] for _ in range(16)]
            selected = [0, 1, 8, 9]
            cut = rows_cols(m, selected, selected)
            r = mm(mm(readers(), m, p), transpose(readers()), p)
            diff = [[int(j == a) - int(j == b) - int(j == c) + int(j == z)
                     for j in range(27)] for a, b, c, z in probes]
            actual = mm(mm(blocks(diff), r, p), transpose(blocks(diff)), p)
            predicted = mm(mm(blocks(d), cut, p), transpose(blocks(d)), p)
            require(actual == predicted and len(basis(r, p)) >= len(basis(cut, p)))
            cases += 1
    print(f"Ternary addition: {cases} two-by-two block cuts over F2 and F5.")
    print("  Two mixed differences have rank 2 in F2 and F5, rank 1 in F3.")


def indices(blocks):
    return [2 * i + a for i in blocks for a in range(2)]


def cut_rank(m, close, p):
    # Independent oracle. A seven-block instance has only 3^7 cut assignments.
    best = 0
    for tags in product(range(3), repeat=len(close)):
        chosen = [i for i, t in enumerate(tags) if t]
        a = [i for i in chosen if tags[i] == 1]
        b = [i for i in chosen if tags[i] == 2]
        if 2 * min(len(a), len(b)) <= best:
            continue
        if all(j not in close[i] for i, j in combinations(chosen, 2)):
            best = max(best, len(basis(rows_cols(m, indices(a), indices(b)), p)))
    return best


def complete(m, close, p):
    """Scalar pivots with whole-block exclusions, two indicators per letter."""
    left, right = [], []
    while True:
        used = {u // 2 for u in left + right}
        banned = set().union(*(close[i] for i in used))
        free = sorted(set(range(len(close))) - banned)
        z = indices(free)
        a = rows_cols(m, z, z)
        if left:
            pivot = inverse(rows_cols(m, left, right), p)
            k = mm(mm(rows_cols(m, z, right), pivot, p), rows_cols(m, left, z), p)
        else:
            k = [[0] * len(z) for _ in z]
        entry = next(((u, v) for i, u in enumerate(z) for j, v in enumerate(z)
                      if v // 2 not in close[u // 2] and k[i][j] != a[i][j]), None)
        if entry is None:
            break
        left.append(entry[0])
        right.append(entry[1])
    require(len(left) <= cut_rank(m, close, p))
    defect = [[(x - y) % p for x, y in zip(row, col)] for row, col in zip(k, zip(*k))]
    rows = basis(transpose(defect), p)
    require(len(rows) <= 2 * len(left))
    drop = {z[j] // 2 for i in rows for j, x in enumerate(defect[i]) if x}
    charged = used | {z[i] // 2 for i in rows}
    require(len(charged) <= 4 * len(left))
    require((drop | banned) <= set().union(*(close[i] for i in charged)))
    kept = [i for i in free if i not in drop]
    ix = [i for i, u in enumerate(z) if u // 2 in kept]
    s = rows_cols(k, ix, ix)
    require(s == transpose(s) and len(basis(s, p)) <= len(left))
    return kept, s, bool(drop)


def block_lift(rng):
    total = Counter()
    for p in (2, 3, 5):
        for trial in range(90):
            n = 7
            # Alternate between dense random tests and low-rank far entries
            # with arbitrary near entries. No host geometry is assumed.
            d = trial % 3 + 1
            g = [[rng.randrange(p) for _ in range(d)] for _ in range(2 * n)]
            m = mm(g, transpose(g), p)
            close = [{i} for i in range(n)]
            for i, j in pairs(n):
                if rng.randrange(5) == 0:
                    close[i].add(j)
                    close[j].add(i)
                if trial % 2 or j in close[i]:
                    for u, v in product(indices([i]), indices([j])):
                        m[u][v] = m[v][u] = rng.randrange(p)
            for i in range(n):
                for u, v in product(indices([i]), repeat=2):
                    m[u][v] = 0
            kept, s, dropped = complete(m, close, p)
            a = rows_cols(m, indices(kept), indices(kept))
            h = basis(s, p)
            v = rows_cols(s, h, range(len(s)))
            t = inverse(rows_cols(s, h, h), p)
            q = 4 if p == 2 else p
            scale = 1 if p == 2 else pow(2, -1, p)
            if h:
                lifted = mm(transpose(v), mm(t, v, q), q)
            else:
                lifted = [[0] * len(s) for _ in s]
            local = []
            for u, w in pairs(len(s)):
                if u // 2 == w // 2:
                    continue
                if kept[w // 2] not in close[kept[u // 2]]:
                    require(a[u][w] == lifted[u][w] % p)
                else:
                    local.append((u, w, a[u][w] - lifted[u][w]))
            total["cases"] += 1
            total["defect"] += dropped
            total["surviving rank"] += int(bool(h))
            # Deleted pairs enter identically on both sides, so enumerate the
            # entire remaining word. Use actual lifted diagonals modulo q.
            for word in product(range(3), repeat=len(kept)):
                chosen = {2 * i + c - 1 for i, c in enumerate(word) if c}
                value = sum(a[i][j] for i, j in combinations(sorted(chosen), 2))
                y = [sum(row[u] for u in chosen) % p for row in v]
                expr = sum(b * y[i] * y[j] for i, row in enumerate(t) for j, b in enumerate(row))
                expr -= sum(lifted[u][u] for u in chosen)
                expr += 2 * sum(c for u, w, c in local if u in chosen and w in chosen)
                require((scale * expr - (2 if p == 2 else 1) * value) % q == 0)
                total["words"] += 1
    require(total["defect"] and total["surviving rank"])
    print("Seven ternary output blocks, F2, F3 and F5:", dict(sorted(total.items())))


def orientation_control():
    # A single pivot (0,1) leaves K[2,3]=0 but K[3,2]=1.
    m = [[0, 1, 1, 0], [1, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]]
    k = [[row[1] * x for x in m[0]] for row in m]
    require(k[2][3] == m[2][3] and k[3][2] != m[3][2])
    require(len(basis(rows_cols(m, [0, 3], [1, 2]), 2)) == 2)
    print("One-sided Schur scan misses a second pivot on four rows.")


if __name__ == "__main__":
    finite_host()
    pair_counts()
    resilient_tables()
    mixed_cut(Random(316))
    block_lift(Random(611))
    orientation_control()
