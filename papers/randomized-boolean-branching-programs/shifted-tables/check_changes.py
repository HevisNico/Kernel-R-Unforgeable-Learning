"""Finite checks for Rank-two changes before the Walsh vote.

Run with Python 3.10+ and assertions enabled. Matrices and vectors are
over GF(2). Integers encode vectors with the first bit least significant.
These toy dimensions isolate proof steps, not the extractor parameters.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from random import Random

from check_square import mul


def dot(x, y):
    return (x & y).bit_count() & 1


def matvec(rows, v):
    return sum(dot(row, v) << j for j, row in enumerate(rows))


def basis(rows):
    pivots = {}
    for value in rows:
        while value:
            i = value.bit_length()-1
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    return tuple(pivots.values())


def units(r):
    return [1 << i for i in range(r)]


def transvection(u, b, x):
    if not u:
        return x
    b ^= (u & -u)*dot(u, b)
    assert dot(u, b) == 0
    return x ^ (u*dot(x, b))


def check_transvections():
    r = 4
    q = 1 << r
    domain = range(q)
    maps = Counter(tuple(transvection(u, b, x) for x in domain)
                   for u, b in product(domain, repeat=2))
    kernel = [Counter() for x in domain]
    for f, count in maps.items():
        assert all(f[f[x]] == x for x in domain)
        assert len(basis(f[x] ^ x for x in units(r))) <= 1
        for x in domain:
            kernel[x][f[x]] += count
        for g in maps:
            assert len(basis(f[g[x]] ^ x for x in units(r))) <= 2

    # Uniform masks give a mixture of identity and the uniform nonzero law.
    stay = Fraction(q+1, 2*q)
    for x in range(1, q):
        for y in domain:
            steps = sum(kernel[x][z]*kernel[z][y] for z in domain)
            expect = stay**2*(x == y) + (1-stay**2)*(y != 0)/(q-1)
            assert Fraction(steps, q**4) == expect
    print(f"Transvections on {r} bits: {len(maps)} distinct maps, "
          f"{len(maps)**2} ordered products and the exact two-step law")


def orthogonal_count(space, constraints):
    # Number of nonzero vectors in 'space' orthogonal to the given columns.
    images = basis(matvec(space, col) for col in constraints)
    return (1 << (len(space)-len(images))) - 1


def compress(r, matrices):
    """Deterministic common direction space from page 3."""
    m = len(matrices[0])
    length = m + (len(matrices)-1).bit_length() + 2
    assert length <= r
    spaces = [basis(rows) for rows in matrices]
    cols = []

    def twice_failure(prefix, unset):
        total = 0
        for space in spaces:
            candidates = orthogonal_count(space, cols)
            fixed = orthogonal_count(space, cols + unset)
            accepted = orthogonal_count(space, cols + unset + [prefix])
            total += candidates-fixed+2*accepted
        return total

    for j in range(length):
        word = 0
        prev = twice_failure(word, units(r))
        for i in range(r):
            unset = units(r)[i+1:]
            lo = twice_failure(word, unset)
            hi = twice_failure(word | (1 << i), unset)
            assert lo+hi == 2*prev
            prev = min(lo, hi)
            if hi < lo:
                word |= 1 << i
        cols.append(word)
    assert all(orthogonal_count(space, cols) == 0 for space in spaces)
    return basis(cols + units(r))[:length]


def check_compression():
    rng = Random(109)
    r = 11
    count = 0
    for _ in range(12):
        matrices = [[rng.randrange(1 << r) for _ in range(4)] for _ in range(5)]
        matrices[0][3] = matrices[0][2]
        matrices[1][0] = 0
        cols = compress(r, matrices)
        for rows in matrices:
            compressed = [matvec(cols, row) for row in rows]
            true_law = Counter(matvec(rows, x) for x in range(1 << r))
            small_law = Counter(matvec(compressed, z) for z in range(1 << len(cols)))
            assert true_law == Counter({v: n << (r-len(cols)) for v, n in small_law.items()})
            count += 1
    print(f"Direction compression: {count} image laws, including deficient maps")


def check_blocks():
    total = 0
    for rows in product(range(8), repeat=6):
        kept = []
        for j in range(0, 6, 2):
            trial = kept + list(rows[j:j+2])
            if len(basis(trial)) == len(trial):
                kept = trial
        assert (len(rows)-len(kept))//2 <= len(rows)-len(basis(rows))
        assert len(basis(kept)) == len(kept)
        total += 1
    print(f"Block deletion: {total} matrices of six rows in three two-row blocks")


def check_scores():
    # Exhaust Boolean tests on a two-bit head and one-bit tail. Compare the
    # empirical MSE with Var(score)/N for two retained independent samples.
    tested = 0
    for table in range(256):
        def c(v, z):
            return (table >> (4*z+v)) & 1
        for p in (1, 2, 3):
            scores = Counter(c(v, z)*c(w, z)*(-1)**dot(p, v ^ w)
                             for v, w, z in product(range(4), range(4), range(2)))
            energy = sum(sum(c(v, z)*(-1)**dot(p, v) for v in range(4))**2
                         for z in range(2))
            assert sum(a*n for a, n in scores.items()) == energy
            mu = Fraction(energy, 32)
            var = sum((a-mu)**2*n for a, n in scores.items()) / 32
            for missing in (0, 1):
                second = Counter({0: 32}) if missing else scores
                mse = sum((Fraction(a+b, 2)-mu)**2*n*m for a, n in scores.items()
                          for b, m in second.items()) / 32**2
                assert mse == (2-missing)*var/4 + (missing*mu/2)**2
                assert mse <= Fraction(1, 2) + Fraction(missing, 4)
                tested += 1
    print(f"Score means and second moments: {tested} cases with zero or one omitted block")


def check_template():
    # Reduced model with GF(8), two choices per group, six groups.
    # A shift permutes the bits in each pair. The 64 tail positions use
    # every pattern. Here we test the shared span, not the overlap budget.
    field, mod, ell = 8, 0b1011, 6
    patterns = range(1 << ell)
    powers = [[1, a, mul(a, a, mod), mul(a, mul(a, a, mod), mod)]
              for a in range(field)]
    code = []
    for t in range(4):
        code.append([dot(ab >> 3, powers[ab & 7][t]) for ab in patterns])

    # The seven independent checks are parities on different four-faces.
    checks = [sum(1 << p for p in patterns if p & pair == pair)
              for pair in patterns if pair.bit_count() == 2][:7]
    assert len(basis(checks)) == 7
    span = ()
    for seed in range(1 << (2*ell)):
        lo, hi = seed & 63, seed >> ell
        selected = [(lo & ~p) | (hi & p) for p in patterns]
        tails = [sum(c[ab] << j for j, ab in enumerate(selected)) for c in code]
        assert not any(matvec(checks, tail) for tail in tails)
        span = basis((*span, *tails))
    assert len(span) <= 1+6+15+20
    # For every coordinate shift the coefficients still lie in that space.
    for shift in patterns:
        for tail in span:
            shifted = sum(((tail >> (p ^ shift)) & 1) << p for p in patterns)
            assert len(basis((*span, shifted))) == len(span)
    print(f"Shared tail template over GF(8): {1 << (2*ell)} indices, "
          f"{len(span)} dimensions, 64 shifts and seven common parity checks")


def check_fixed_points():
    # Each restricted fixed set contains the kernel of a linear form.
    # At the boundary, all seven nonzero forms on three bits can leave only
    # three of seven fixed at each nonzero word. Test the strict size cutoff.
    for size in range(1, 7):
        for forms in combinations_with_replacement(range(8), size):
            fixed = max(sum(not dot(a, x) for a in forms) for x in range(1, 8))
            assert 2*fixed >= size
    assert all(sum(not dot(a, x) for a in range(1, 8)) == 3 for x in range(1, 8))
    print("Fixed-point argument: all multisets of up to six forms and the seven-form boundary")


def check_transcript():
    # A toy adaptive decision tree, with full evaluation of each recorded
    # score product. Any change off the recorded tails must be invisible.
    def run(colors):
        seen, transcript = set(), []
        x = 1
        for _ in range(3):
            scores = []
            for i in range(3):
                z, u, v = (x+i) % 16, (3*x+i) % 8, (x+2*i+1) % 8
                seen.add(z)
                p = 4+colors[z]
                scores.append(dot(p, u)*dot(p, v)*(-1)**dot(4+i, u ^ v))
            transcript.append(tuple(scores))
            x = (2*x + scores.index(max(scores))) % 8
        return seen, transcript

    baseline = run([0]*16)
    unseen = sorted(set(range(16))-baseline[0])
    assert unseen
    for fill in product(range(3), repeat=len(unseen)):
        colors = [0]*16
        for z, color in zip(unseen, fill):
            colors[z] = color
        assert run(colors) == baseline
    print(f"Adaptive transcript: all {3**len(unseen)} recolorings off "
          f"{len(baseline[0])} sampled tails")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    check_transvections()
    check_compression()
    check_blocks()
    check_scores()
    check_template()
    check_fixed_points()
    check_transcript()
