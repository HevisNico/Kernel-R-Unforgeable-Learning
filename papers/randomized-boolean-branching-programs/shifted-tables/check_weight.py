"""Finite checks for Binary polynomials of small weight.

Use Python 3.10+ without -O. These computations check finite steps,
not the asymptotic constants of the structural theorem.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, factorial
from random import Random

from check_changes import basis, matvec
from check_partitions import degree, tables
from check_repairs import walsh


def support(table):
    while table:
        bit = table & -table
        yield bit.bit_length()-1
        table ^= bit


def affine_rank(points):
    return len(basis((x << 1) | 1 for x in points))


def check_distance():
    small = 0
    for table in range(1, 1 << 16):
        h = 4-degree(table, 4)
        weight = table.bit_count()
        assert weight >= 1 << h
        if 2*weight < 3*(1 << h):
            assert weight == 1 << h
            assert affine_rank(support(table)) == h+1
            small += 1
    print(f"Distance: 65535 nonempty four-bit sets, {small} below 1.5 times minimum")


def parity(x):
    return x.bit_count() & 1


def xor_of(points):
    answer = 0
    for x in points:
        answer ^= x
    return answer


def check_dependencies():
    # The first six-point set has no affine dependencies of size four.
    # Inspect the minimal subsets in the proof, with exact probabilities.
    counts = Counter()
    hash_count = 0
    incidences = 0
    for n, h, points in ((4, 2, [0, 1, 2, 4, 8, 15]),
                         (5, 3, [0, 1, 2, 4, 8, 15, 16, 17, 18, 20, 24, 31]),
                         (5, 3, list(range(8)))):
        assert degree(sum(1 << x for x in points), n) <= n-h
        maps = list(product(range(1 << n), repeat=h-2))
        hash_count += len(maps)
        for matrix in maps:
            sums = Counter()
            for u in points:
                sums[matvec(matrix, u)] ^= (u << 1) | 1
            assert not any(sums.values())
        for x in points:
            covered = set()
            others = [u for u in points if u != x]
            for t in range(3, min(len(others), n+1)+1, 2):
                for sub in combinations(others, t):
                    if xor_of(sub) != x or affine_rank(sub) != t:
                        continue
                    assert len(basis(y ^ x for y in sub)) == t-1
                    hits = {m for m in maps if all(
                        matvec(m, y ^ x) == 0 for y in sub)}
                    assert len(hits)*2**((h-2)*(t-1)) == len(maps)
                    counts[t] += 1
                    covered.update(hits)
            assert covered == set(maps)
            incidences += len(covered)
    assert counts[5] > 0
    print(f"Projection: {hash_count} maps, {incidences} point-map pairs, "
          f"{counts[3]} triples and {counts[5]} quintuples")


def check_convolution():
    # Count ordered t-tuples by exact Walsh inversion. A finite partial
    # sum in Lemma 3 suffices whenever it is already at least one.
    seen = checks = 0
    for sample in tables(5, 2):
        for table in (sample, ((1 << 32)-1) ^ sample):
            seen += 1
            if not table:
                continue
            points = list(support(table))
            freq = walsh([(table >> i) & 1 for i in range(32)])
            assert sum(v*v for v in freq) == 32*len(points)
            # Here d=2, h=3, l=1 throughout, also for lower degrees.
            pending = {x: 0 for x in points}
            for t in (3, 5, 7):
                if not pending:
                    break
                counts = walsh([v**t for v in freq])
                assert sum(counts) == 32*len(points)**t
                assert all(x >= 0 and x % 32 == 0 for x in counts)
                for x in list(pending):
                    pending[x] += ((counts[x]//32) * (1 << (7-t))
                                   * (factorial(7)//factorial(t)))
                    if pending[x] >= (1 << 6)*factorial(7):
                        del pending[x]
            assert not pending
            checks += len(points)
    assert seen == 65536
    print(f"Odd sums: {seen} five-bit quadratic functions, {checks} support points")


def check_remainder():
    # Counting units. For T contained in S the triple convolution
    # 1_T * 1_S * 1_S has fourth power at most E(T) E(S) |S|^2.
    rng = Random(109)
    for _ in range(512):
        s = [rng.randrange(2) for _ in range(64)]
        t = [bit & rng.randrange(2) for bit in s]
        fs, ft = walsh(s), walsh(t)
        es = sum(v**4 for v in fs)//64
        et = sum(v**4 for v in ft)//64
        triple = [v//64 for v in walsh([a*a*b for a, b in zip(fs, ft)])]
        assert max(triple)**4 <= et*es*sum(s)**2
        # The heavy cosets found from the mass function may differ
        # from those removed in the energy step.
        pairs = [v//64 for v in walsh([a*a for a in fs])]
        for base in range(0, 64, 8):
            group = [y for y in range(base, base+8) if s[y] and not t[y]]
            for x in range(64):
                assert sum(pairs[x ^ y] for y in group) <= sum(
                    pairs[x ^ base ^ v] for v in range(8))
    print("Remainders: 512 energy inequalities and 262144 coset comparisons")


def transform(values):
    out = list(values)
    for i in range(len(values).bit_length()-1):
        for j in range(len(values)):
            if (j >> i) & 1:
                out[j] ^= out[j ^ (1 << i)]
    return out


def check_charts():
    # Three 7-flats share one coordinate and have six private ones.
    # In the second layout two flats intersect and one has a new tag.
    rng = Random(23)
    charts = changes = 0
    mask = 63
    monomials = [i for i in range(128) if i.bit_count() <= 2]
    for tags in ((0, 0, 0), (0, 0, 1)):
        for _ in range(128):
            original = []
            for _ in range(3):
                coefficients = [0]*128
                for m in monomials:
                    coefficients[m] = rng.randrange(2)
                original.append(transform(coefficients))
            for i, local in enumerate(original):
                # The separator forms are the private coordinates.
                # Index the chart system by their complements.
                observed = [local[x ^ mask] for x in range(128)]
                for z in (0, 64):
                    for j in range(3):
                        if j != i and tags[i] == tags[j]:
                            observed[mask | z] ^= original[j][z]
                changes += sum(observed[x ^ mask] != local[x] for x in range(128))
                anf = transform(observed)
                for a, b in product(range(3), range(3, 6)):
                    fixed = (1 << a) | (1 << b)
                    assert all(not c or x & fixed or x.bit_count() <= 2
                               for x, c in enumerate(anf))
                    charts += 1
                glued = transform([c if x & 7 != 7 and x & 56 != 56 else 0
                                   for x, c in enumerate(anf)])
                assert [glued[x ^ mask] for x in range(128)] == local
    assert changes > 0
    print(f"Gluing: {charts} charts, {changes} overlapping values corrected")


def check_extremizers():
    examples = 0
    for c, h in product(range(1, 5), range(1, 8)):
        n = c*(h+1)
        # Odd subsets of the basis vectors of one block form its affine hull.
        spaces = [[j << (i*(h+1)) for j in range(1 << (h+1)) if parity(j)]
                  for i in range(c)]
        assert all(len(v) == 1 << h and affine_rank(v) == h+1 for v in spaces)
        points = [x for space in spaces for x in space]
        assert len(set(points)) == c*(1 << h)
        assert affine_rank(points) == len(basis(points)) == n
        for space in spaces:
            coords = [i for i in range(n) if any((x >> i) & 1 for x in space)]
            for k in range(h):
                for indices in combinations(coords, k):
                    mask = sum(1 << i for i in indices)
                    assert not sum(x & mask == mask for x in space) % 2
        examples += 1
    print(f"Extremizers: {examples} full-rank examples, all lower moments vanish")


def check_inner_code():
    # Greedy conditional expectation for the inner list on page 5.
    k, length = 5, 64
    q = 1 << k
    counts = [0]*q
    signs = [[parity(x & w) for w in range(q)] for x in range(q)]
    def loss(remaining):
        ways = [comb(remaining, j) for j in range(remaining+1)]
        return [sum(weight for j, weight in enumerate(ways)
                    if abs(2*(start+j)-length)*2 > length)
                for start in range(length-remaining+1)]

    current = (q-1)*loss(length)[0]
    assert current < 1 << length
    for pos in range(length):
        penalties = loss(length-1-pos)
        choices = [sum(penalties[counts[w]+row[w]] for w in range(1, q))
                   for row in signs]
        assert 2*sum(choices) == q*current
        best = min(range(q), key=choices.__getitem__)
        assert 2*choices[best] <= current
        counts = [old+bit for old, bit in zip(counts, signs[best])]
        current = choices[best]
    assert current == 0
    bias = max(abs(2*c-length) for c in counts[1:])
    assert 2*bias <= length
    print(f"Inner code: 64 decisions, maximum parity bias {bias}/{length}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_distance()
    check_dependencies()
    check_convolution()
    check_remainder()
    check_charts()
    check_extremizers()
    check_inner_code()
