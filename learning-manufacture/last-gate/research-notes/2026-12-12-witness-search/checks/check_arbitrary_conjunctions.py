"""Finite controls for the two-level argument. Python 3.12, standard library."""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

from check_indicator_support import G
from check_parity_repair import e, fold, h, h2


def reduce_family(family, core, u, p, factor):
    # The denominator in the frequency test uses the size BEFORE splitting.
    heavy = [a for a in family if len(a & core) > u]
    chosen = set()
    while True:
        alive = [a for a in heavy if len(a & chosen) < p]
        counts = Counter(j for a in alive for j in a-core-chosen)
        next_name = next((j for j in sorted(counts)
                          if factor*counts[j] > len(family)), None)
        if next_name is None:
            break
        chosen.add(next_name)
    assert len(chosen) <= p*factor
    assert all(factor*v <= len(family) for v in counts.values())
    return [a-core-chosen for a in alive], chosen


def families(rng):
    # All support families on four names. The two projections are tested
    # even when the first one leaves duplicate or empty supports.
    count = deleted = 0
    supports = [frozenset(j for j in range(4) if m >> j & 1) for m in range(16)]
    for mask in range(1 << 16):
        family = [a for j, a in enumerate(supports) if mask >> j & 1]
        left, f = reduce_family(family, {0}, 0, 2, 4)
        core = {1, 2, 3}-f
        final = [a for a in left if len(a & core) > 0]
        assert 4*len(final) <= len(core)*len(family)
        deleted += bool(f)
        count += 1
    print("All support families", count, "nonempty selections", deleted)

    count = 0
    for _ in range(600):
        n = rng.randint(18, 88)
        universe = set(range(n))
        core = set(rng.sample(range(n), n//4))
        family = [set(rng.sample(range(n), rng.randrange(1, n//2))) for _ in range(40)]
        family += [set(a) for a in family[:8]]
        factor = rng.randrange(2, 11)
        left, f = reduce_family(family, core, 1, rng.randint(1, 5), factor)
        rest = sorted(universe-core-f)
        # Additional names absorbed in the second closure can only drop rates.
        extra = set(rest[:len(rest)//10])
        left = [a-extra for a in left]
        for j in range(5):
            k = set(rng.sample(rest, len(rest)//3))-extra
            next_level = [a for a in left if len(a & k) > j]
            assert factor*(j+1)*len(next_level) <= len(k)*len(family)
            count += 1
    print("Crossing families, two-step bounds", count)

    # The star from the previous note leaves many terms, each with a
    # different outside name. The next heavy test sees at most two of them.
    common = set(range(16))
    star = [common | {j} for j in range(16, 40)]
    left, f = reduce_family(star, common, 2, 3, 8)
    assert not f and len(left) == 24
    assert sum(bool(a & {23, 37}) for a in left) == 2


def transform(table, variables):
    out = list(table)
    for i in range(variables):
        for m in range(1 << variables):
            if m >> i & 1:
                out[m] ^= out[m ^ (1 << i)]
    return out


def joint(m, size, cut):
    mask = (1 << size)-1
    return (m & mask).bit_count() >= cut and (m >> size).bit_count() >= cut


def inverse_chains(rng):
    # The two blocks have three bits each. One coordinate per block
    # controls each triangular chain. Entries are Boolean functions.
    count = paths = 0
    for _ in range(120):
        size = 6
        upper = {(j, k): rng.randrange(16) for j in range(size)
                 for k in range(j+1, size)}
        # The right-hand sides omit all monomials large in both blocks.
        rhs = [transform([0 if joint(m, 3, 2) else rng.randrange(2)
                          for m in range(64)], 6) for _ in range(size)]
        solutions = [[] for _ in range(size)]
        for x in range(64):
            address = (x & 1) + 2*((x >> 3) & 1)
            use = lambda j, k: (upper[j, k] >> address) & 1
            v = [0]*size
            for j in reversed(range(size)):
                v[j] = rhs[j][x]
                for k in range(j+1, size):
                    v[j] ^= use(j, k)*v[k]
                solutions[j].append(v[j])
            # Compare with explicit expansion over all increasing paths.
            total = 0
            for chosen in range(1 << (size-1)):
                path = [0] + [j for j in range(1, size) if chosen >> (j-1) & 1]
                total ^= rhs[path[-1]][x]*all(use(i, j) for i, j in zip(path, path[1:]))
                paths += 1
            assert v[0] == total
        for values in solutions:
            coeffs = transform(values, 6)
            assert not any(c and joint(m, 3, 3) for m, c in enumerate(coeffs))
            count += 1
    # Without nesting, three successive fresh pairs of control bits
    # can multiply the constant right-hand side into the full monomial.
    values = [int(all(x >> i & 1 and x >> (3+i) & 1 for i in range(3)))
              for x in range(64)]
    assert transform(values, 6)[63] == 1
    print("Inverse coordinates", count, "paths", paths, "non-nested failure checked")


def sparse_subsets():
    # A finite analogue of retaining a smaller difference while avoiding
    # all specified later sets. Each obstruction forbids three or more hits.
    candidates = set(range(20))
    forbidden = [{j, (j+1) % 20, (j+3) % 20, (j+7) % 20} for j in range(20)]
    bad = sum(any(len(set(sample) & a) >= 3 for a in forbidden)
              for sample in combinations(candidates, 4))
    total = comb(20, 4)
    assert bad*20**3 <= len(forbidden)*comb(4, 3)*4**3*total
    assert 0 < bad < total
    print("Subset choices", total, "admissible", total-bad)


def conditional_products():
    # Two prior switches and one new switch. The new one misses the
    # row fixed to the prescribed value. Its free slot can be solved once.
    count = 0
    for t, a, b in product(G, (e, h), (e, h2)):
        possible = [z for z in G if fold([e, a, e, b, z, h, h2, e, h]) == t]
        assert len(possible) == 1
        z = possible[0]
        for y in (e, h):
            assert {fold([a, b, z, y, e, h, h2, w, h]) for w in G} == set(G)
            count += 60
    print("Conditional product cases", count)


def anchor_truncation(rng):
    # Four old bits in two blocks and five binary exterior rows. Terms
    # can have the same support with different predicates and coefficients.
    checked = 0
    for _ in range(100):
        w = rng.randrange(32)
        terms = [(rng.randrange(32), rng.randrange(32), rng.randrange(1 << 16))
                 for _ in range(9)]
        terms += [terms[0], (31, w ^ 31, 65535)]
        for y in range(32):
            def value(a, b):
                return sum((c >> b & 1) for m, label, c in terms
                           if (a ^ label) & m == 0) % 2
            # At every mixture the long terms with common rejections vanish.
            if any(not (m & (w ^ label) & (y ^ label))
                   for m, label, _ in terms if m.bit_count() >= 4):
                continue
            for x in range(16):
                tab = [value(a ^ w, x) for a in range(32)]
                coeff = transform(tab, 5)
                for k, c in enumerate(coeff):
                    if c and k & ~(w ^ y) == 0:
                        assert any(m.bit_count() < 4 and k & ~m == 0
                                   for m, _, _ in terms)
                assert transform(coeff, 5)[w ^ y] == value(y, x)
                checked += 1
    assert checked
    print("Hybrid coefficient cases", checked)


def prefix_ranks():
    # Prefix i is one iff the first i bits of the two arguments differ
    # pairwise. The derivative in the final left bit cancels every
    # shorter prefix, even for an arbitrary XOR of shorter prefixes.
    checked = 0
    for j in range(1, 9):
        n = 1 << (j-1)
        low = n-1
        columns = list(range(n))  # final right bit is fixed at zero
        for combination in range(n, 2*n):
            # Tabulate the XOR by the coordinatewise difference.
            f = [sum((combination >> (i-1)) & 1 for i in range(1, j+1)
                     if (x & ((1 << i)-1)) == (1 << i)-1) % 2 for x in range(2*n)]
            derivative = [f[t] ^ f[t+n] for t in range(n)]
            assert sum(derivative) == 1 and derivative[low] == 1
            # The resulting n x n matrix must be a permutation matrix.
            assert len({c ^ low for c in columns}) == n
            checked += 1
    print("Nonempty prefix combinations", checked, "maximum derivative rank", n)


def gate_errors():
    # At every positive either a modeled final test is nonzero or the
    # model first disagrees with a gate. No count of all readouts is needed.
    count = 0
    for a, b, c, u, v, d in product((0, 1), repeat=6):
        actual = (a*b ^ c)*b
        discrepancies = (u ^ a*b, v ^ (u ^ c)*b)
        if actual ^ d:
            assert any(discrepancies) or v ^ d
        count += 1
    print("Chronological checks", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    random = Random(621106)
    families(random)
    inverse_chains(random)
    sparse_subsets()
    conditional_products()
    anchor_truncation(random)
    gate_errors()
    prefix_ranks()
