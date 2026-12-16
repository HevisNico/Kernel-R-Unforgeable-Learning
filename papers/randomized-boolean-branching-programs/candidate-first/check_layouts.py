"""Finite checks for How many reads can be moved? (Python 3.10+).

The small examples check individual arguments. They do not instantiate
the extractors or certify the large-parameter estimates.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb


def mul(x, y):
    """F_8 in the polynomial basis modulo X^3 + X + 1."""
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x & 8:
            x ^= 11
        y >>= 1
    return z


def evaluate(coef, x):
    a = 0
    for b in reversed(coef):
        a = mul(a, x) ^ b
    return a


def placements():
    words = [tuple(evaluate(c, x) for x in range(8))
             for c in product(range(8), repeat=4)]
    projections = 0
    for a, b, c, d in combinations(range(8), 4):
        assert len({(w[a], w[b], w[c], w[d]) for w in words}) == 8**4
        projections += 1
    # A common cyclic offset in each of two layouts. Reduction to width
    # three has maximum point probability 3/8 per evaluation.
    choices = full = 0
    for w in words:
        for i, j in product(range(3), repeat=2):
            rows = [(r, (w[r] + i) % 3) for r in range(4)]
            rows.extend((r, (w[r + 4] + j) % 3) for r in range(4))
            count = Counter(rows)
            repeats = len(rows) - len(count)
            assert repeats <= 2 * sum(a // 2 for a in count.values())
            choices += 1
            full += repeats == 4
    # Four repeats imply, in particular, equality on the first two rows.
    assert 0 < Fraction(full, choices) <= Fraction(3, 8)**2
    print(f"Placements: {projections} four-point projections of {len(words)} "
          f"cubics, {choices} pairs of columns, {full} complete overlaps")


def masks(n, k):
    return [sum(1 << x for x in s) for s in combinations(range(n), k)]


def local_estimates():
    # Test the overlap charge for all triples of three-bit pieces.
    # A fragile piece has at least two marks, one change from all three.
    n = 6
    trials = masks(n, 3)
    marks = list(range(1 << n))
    probs = [Fraction(2**r * 3**(n-r), 5**n) for r in range(n + 1)]
    weights = [probs[x.bit_count()] for x in marks]
    assert sum(weights) == 1
    events = {s: {x for x in marks if (x & s).bit_count() >= 2}
              for s in trials}
    base = 3 * Fraction(2, 5)**2 * Fraction(3, 5) + Fraction(2, 5)**3
    tests = changes = 0
    for a, b, c in product(trials, repeat=3):
        q = 9 - (a | b | c).bit_count()
        mass = sum(weights[x] for x in events[a] & events[b] & events[c])
        assert mass <= base**3 * Fraction(5, 2)**q
        tests += 1
        for delta in marks:
            used = sum((delta & p).bit_count() for p in (a, b, c))
            assert used <= delta.bit_count() + q
            changes += 1
    print(f"Local events: {tests} product bounds, {changes} change charges")


def coupling():
    kernels = paths = 0
    for n in range(4, 10):
        d = n // 2
        all_sets = masks(n, d)
        for k in range(min(3, d) + 1):
            for forced in masks(n, k):
                dist = Counter()
                for r in all_sets:
                    missing = (forced & ~r).bit_count()
                    available = [i for i in range(n)
                                 if r >> i & 1 and not forced >> i & 1]
                    weight = Fraction(1, len(all_sets) * comb(len(available), missing))
                    for drops in combinations(available, missing):
                        out = (r | forced) ^ sum(1 << i for i in drops)
                        assert out & forced == forced and out.bit_count() == d
                        assert (out & ~r).bit_count() == missing <= k
                        dist[out] += weight
                        paths += 1
                size = comb(n-k, d-k)
                assert len(dist) == size and set(dist.values()) == {Fraction(1, size)}
                kernels += 1
    print(f"Forcing: {kernels} exact conditional laws, {paths} coupled outcomes")


def local_density():
    # Compare hypergeometric laws exactly on every marginal after forcing.
    n, d = 8, 4
    all_sets = masks(n, d)
    comparisons = 0
    for k in range(4):
        forced = (1 << k) - 1
        law = [r for r in all_sets if r & forced == forced]
        for s in range(1 << n):
            p = Counter(r & s for r in law)
            uniform = Counter(r & s for r in all_sets)
            for z, count in uniform.items():
                ratio = Fraction(p[z] * len(all_sets), count * len(law))
                assert ratio <= Fraction(len(all_sets), len(law))
                comparisons += 1
    print(f"Density: {comparisons} nonempty marginal comparisons")


def entropy():
    # P on N sets has probability a/b of B (size m), uniform on each part.
    # Exponentiate b times the two-part entropy inequality, avoiding floats.
    cases = 0
    for N in range(2, 30):
        for m in range(1, N):
            for b in range(1, 21):
                for a in range(b + 1):
                    power = (Fraction(a * N, b * m)**a
                             * Fraction((b-a) * N, b * (N-m))**(b-a))
                    assert power >= 1
                    assert power * 2**b >= Fraction(N, m)**a
                    cases += 1
    print(f"Entropy: {cases} exact two-part inequalities")


if __name__ == "__main__":
    placements()
    local_estimates()
    coupling()
    local_density()
    entropy()
