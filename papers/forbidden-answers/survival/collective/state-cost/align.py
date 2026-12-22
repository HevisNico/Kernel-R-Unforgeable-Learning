"""Finite checks for 'Can three messages hide the order?'

Use Python 3.10+ and run python3 -B align.py with assertions enabled.
Integers represent binary vectors. The final signs and counts use F_3.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
from random import Random


V = tuple(range(8))
LINES = tuple((a, b, c) for a, b, c in combinations(V[1:], 3) if a ^ b == c)


def linear(cols, v):
    result = 0
    for i, col in enumerate(cols):
        if (v >> i) & 1:
            result ^= col
    return result


def digits(c):
    return sum((comb(c, i) % 3) * i for i in (1, 3, 9))


def triangle_counts(rows):
    anchor = rows[0][0]
    direct = [row.count(anchor) for row in rows[1:]]
    counts = []
    for a, b, c in LINES:
        count = sum(x == y == rows[c][i ^ j]
                    for i, x in enumerate(rows[a]) for j, y in enumerate(rows[b]))
        counts.append(count)
    return direct, counts


def degrees(rows, shifts):
    messages, values = defaultdict(set), defaultdict(set)
    for row, shift in zip(rows, shifts):
        for x, z in enumerate(row):
            h = x ^ shift
            messages[h].add(z)
            values[z].add(h)
    return max(map(len, messages.values())), max(map(len, values.values()))


def check_seven():
    assert len(LINES) == 7
    rng = Random(143)
    cases = fallback = 0
    for colors in product(range(3), repeat=len(V)):
        cols = [rng.randrange(4) for _ in range(3)]
        shifts = [linear(cols, v) for v in V]
        # At value 1 merge some messages with value 0. Values 2 and 3
        # can merge with one another but never with either of the first two.
        rows = []
        for v in V:
            corrected = [colors[v], rng.randrange(3), rng.randrange(3, 6), rng.randrange(3, 6)]
            rows.append([corrected[x ^ shifts[v]] for x in range(4)])
        k, d = degrees(rows, shifts)
        assert k <= 3 and d <= 2
        direct, triangles = triangle_counts(rows)
        assert max(direct) <= 2 and max(triangles) <= 12
        assert all(digits(c) == c for c in triangles)
        assert any(c*c % 3 for c in direct) or any(map(digits, triangles))
        if colors[0] not in colors[1:]:
            fallback += 1
            assert any(colors[a] == colors[b] == colors[c] for a, b, c in LINES)
            assert any(triangles)
        cases += 1
    disjoint = [[(v, x) for x in range(4)] for v in V]
    assert not any(sum(triangle_counts(disjoint), []))
    print(f"Triangles: {cases} colorings, {fallback} with an isolated reference,"
          " disjoint control rejected")


def differences(points):
    return {a ^ b for a, b in combinations(points, 2)}


def check_size():
    minima = {}
    for mask in range(1, 1 << 16):
        points = [v for v in range(16) if mask >> v & 1]
        r = len(points)
        minima[r] = min(minima.get(r, 16), len(differences(points)))
    assert all(minima[r] == (1 << (r-1).bit_length()) - 1 for r in minima)
    assert minima[4] == 3 and minima[5] == 7
    print("Sums: 65535 nonempty subsets, minimum for 3, 4, 5 and 9 points",
          [minima[r] for r in (3, 4, 5, 9)])


def count_cliques(entries, p):
    # Translation sets the first vertex and offset to zero. The remaining
    # entries are just the pairs on the edges from the first vertex.
    return sum(len({v for v, _ in star}) == p-1 and
               all((v ^ w, x ^ y) in entries
                   for (v, x), (w, y) in combinations(star, 2))
               for star in combinations(sorted(entries), p-1))


def check_five():
    # At any fixed h at most two labels occur. One label combines three
    # nonzero values in a plane. Its four-point witness cannot extend to five.
    rng = Random(2315)
    for _ in range(32):
        cols = [rng.randrange(8) for _ in range(3)]
        shifts = [linear(cols, v) for v in V]
        rows = []
        for v in V:
            corrected = [0, 1, 1, 1] + [rng.choice((2, 3)) for _ in range(2)] + [4, 5]
            rows.append([corrected[x ^ shifts[v]] for x in V])
        k, d = degrees(rows, shifts)
        assert k <= 2 and d == 3
        entries = defaultdict(set)
        for v in V[1:]:
            for x, z in enumerate(rows[v]):
                entries[z].add((v, x))
        assert count_cliques(entries[1], 4) > 0
        assert {z for z, seen in entries.items() if count_cliques(seen, 5)} == {0}
    print("Five vertices: 32 trials, four vertices admit an extra message,"
          " five retain just the reference")


def signed_subset_check():
    # Precompute the small Boolean table once, then evaluate the double sum
    # directly for every subset by two subset transforms.
    cases = multiple = 0
    for p, limit in ((3, 6), (5, 7)):
        universe = [(v, x) for v in range(1, limit+1) for x in range(2)]
        hits = []
        for mask in range(1 << len(universe)):
            seen = {e for j, e in enumerate(universe) if mask >> j & 1}
            hits.append(count_cliques(seen, p))
        truth = [int(c > 0) for c in hits]
        multiple += sum(c > 1 for c in hits)
        signed = truth.copy()
        for sign in (-1, 1):
            for j in range(len(universe)):
                bit = 1 << j
                for mask in range(len(signed)):
                    if mask & bit:
                        signed[mask] = (signed[mask] + sign*signed[mask ^ bit]) % 3
        assert signed == truth
        cases += len(hits)
    assert multiple
    # The outer sum counts distinct messages, independently of clique counts.
    for q in range(1, 64):
        assert sum((-1)**(j+1)*comb(q, j) for j in range(1, q+1)) == 1
    print(f"Subset sum: {cases} hit sets, {multiple} with multiple stars,"
          " outer sum through 63 messages")


def span(vectors):
    seen = {0}
    for v in vectors:
        seen.update([x ^ v for x in seen])
    return frozenset(seen)


SPACES = sorted({span(xs) for xs in product(V, repeat=3)},
                key=lambda u: (len(u), sorted(u)))
FULL = frozenset(V)
ZERO = frozenset({0})
BELOW = {u: [v for v in SPACES if v < u] for u in SPACES}
BASES = {u: next(xs for xs in combinations(sorted(u), len(u).bit_length()-1)
                 if span(xs) == u) for u in SPACES}


def partition(prefix=(0,), top=0):
    """Restricted growth words, one per partition."""
    if len(prefix) == 8:
        yield prefix
        return
    for new in range(top+2):
        yield from partition(prefix+(new,), max(top, new))


def agreement(u, c):
    return span(a ^ b for a, b in combinations(u, 2) if c[a] == c[b])


def all_maps(u):
    for images in product(range(4), repeat=len(BASES[u])):
        values = {0: 0}
        for v, image in zip(BASES[u], images):
            values.update({a ^ v: x ^ image for a, x in values.items()})
        yield values


def check_spaces():
    assert len(SPACES) == 16
    cases = flags = multiple = maps = 0
    for colors in partition():
        good = {u for u in SPACES[1:] if agreement(u, colors) == u}
        weights = {}
        for u in SPACES[1:]:
            if u in good:
                weights[u] = (1-sum(weights.get(v, 0) for v in BELOW[u])) % 3
        assert sum(weights.values()) % 3 == int(bool(good))
        if good:
            assert frozenset().union(*good) in good
            multiple += len(good) > 1
        else:
            flags += 1
            u, past = FULL, set()
            while u != ZERO:
                sub = agreement(u, colors)
                nxt = next(v for v in BELOW[u] if len(v)*2 == len(u) and sub <= v)
                layer = {colors[x] for x in u - nxt}
                assert layer and layer.isdisjoint(past)
                past.update(layer)
                u = nxt
            assert colors[0] not in past and len(set(colors)) >= 4
        if cases % 29 == 0:
            cols = [(cases >> j) & 3 for j in (0, 2, 4)]
            target = [linear(cols, v) for v in V]
            for u in SPACES[1:]:
                successes = 0
                for candidate in all_maps(u):
                    measured = {v: (target[v] ^ candidate[v], colors[v]) for v in u}
                    if agreement(u, measured) == u:
                        assert all(candidate[v] == target[v] for v in u)
                        successes += 1
                    maps += 1
                assert successes == int(u in good)
        cases += 1
    assert cases == 4140 and flags and multiple
    assert all(agreement(u, [v.bit_length() for v in V]) != u for u in SPACES[1:])
    print(f"Subspaces: {cases} partitions, {flags} flags, {multiple} with"
          f" multiple certificates, {maps} linear maps")


def check_cosets():
    # All nonempty affine flats in the three-bit orientation space.
    families = {u: sorted({frozenset(x ^ t for x in u) for t in V},
                          key=min) for u in SPACES}
    flats = [c for classes in families.values() for c in classes]
    histogram = Counter()
    for a, b, c in product(flats, repeat=3):
        count = sum(x ^ y in c for x, y in product(a, b))
        assert not count or count & (count-1) == 0
        histogram[count] += 1
    assert len(flats) == 51 and max(histogram) == 64

    # A different subspace on each edge. Plant a solution, then optionally
    # permit a second coset. Tabulate the systems by their right sides.
    rng = Random(2315)
    edges = list(combinations(range(5), 2))
    multiple = 0
    for _ in range(64):
        sample = (0,) + tuple(rng.choice(V) for _ in range(4))
        membership = []
        for i, j in edges:
            options = families[rng.choice(SPACES)]
            first = next(c for c in options if sample[i] ^ sample[j] in c)
            second = rng.choice(options)
            membership.append({x: int(x not in first) for x in first | second})
        counts = Counter()
        for rest in product(V, repeat=4):
            xs = (0,) + rest
            key = []
            for (i, j), choices in zip(edges, membership):
                diff = xs[i] ^ xs[j]
                if diff not in choices:
                    break
                key.append(choices[diff])
            else:
                counts[tuple(key)] += 1
        assert len(set(counts.values())) == 1
        size = next(iter(counts.values()))
        assert size & (size-1) == 0
        assert 1 <= len(counts) <= 2**len(edges) < 3**7
        assert sum(counts.values()) % (3**7)
        multiple += len(counts) > 1
    assert multiple
    print(f"Affine sets: {sum(histogram.values())} triples,"
          f" {multiple} of 64 five-vertex checks have multiple consistent systems")


def check_limit():
    for m in (0, 2, 8, 26):
        part = 1 << max(1, (m-1).bit_length())
        width = 4*part*part
        rows = [[0 if v == 0 else 1 if v <= 3 else 2] +
                [10+x for x in range(1, width)] for v in V]
        for j in range(m):
            s, t = part*part+j, 2*part*part+part*j
            rows[1][s] = rows[2][t] = rows[3][s ^ t] = width+10+j
        assert all(len(set(row)) == width for row in rows)
        assert degrees(rows, [0]*8) == (3, 3 if m else 1)
        # Row injectivity fixes both offsets once the message is specified.
        index = [{z: i for i, z in enumerate(row)} for row in rows]
        counts = [sum(ix ^ index[b][z] == index[c][z] for z, ix in index[a].items()
                      if z in index[b] and z in index[c]) for a, b, c in LINES]
        assert counts == [m+1] + [0]*6
        if m <= 8:
            assert triangle_counts(rows)[1] == counts
    assert digits(27) == 0
    print("Triangle control: 1, 3, 9 and 27 witnesses, at most once per version"
          " for each occurring message, low three digits of 27 vanish")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_seven()
    check_size()
    check_five()
    signed_subset_check()
    check_spaces()
    check_limit()
    check_cosets()
