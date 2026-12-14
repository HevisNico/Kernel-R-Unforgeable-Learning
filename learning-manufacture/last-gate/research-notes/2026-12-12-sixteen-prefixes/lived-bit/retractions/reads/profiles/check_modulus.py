"""Finite checks for modulus.md. Python 3.10+, standard library.

These computations test exact identities, not the asymptotic choice of
the number of hidden variables.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb


def residue_counts(q, coeffs):
    hist = [1] + [0] * (q-1)
    for a in coeffs:
        hist = [hist[i] + hist[(i-a) % q] + hist[(i-2*a) % q] for i in range(q)]
    return hist


def denominators():
    cases = 0
    for q, depth in [(2, 12), (5, 6), (7, 4), (11, 3), (17, 3), (37, 2)]:
        for size in range(1, depth + 1):
            for word in product(range(1, q), repeat=size):
                counts = residue_counts(q, word)
                assert sum(counts) == 3**size
                assert any(v % 3 for v in counts)
                cases += 1
        for size in (10, 31, 100):
            hist = residue_counts(q, [1]*size)
            assert max(Fraction(v, 3**size).denominator for v in hist) == 3**size
    assert residue_counts(3, (1, 1)) == [3, 3, 3]
    print("Nonzero coefficient lists", cases, "plus long sums and modulus-three control")


def essential():
    # All triangular changes z_i = y_i - g(y_{i-1}) modulo three.
    # Each coefficient pattern is then evaluated modulo five.
    n, q = 4, 5
    words = list(product(range(3), repeat=n))
    cases = 0
    for g in product(range(3), repeat=3):
        image = {y: tuple((v-g[u]) % 3 for u, v in zip((0,)+y, y)) for y in words}
        assert len(set(image.values())) == len(words)
        for coeff in product(range(q), repeat=n):
            nonzero = sum(a != 0 for a in coeff)
            vals = {y: sum(a*z for a, z in zip(coeff, image[y])) % q for y in words}
            support = [i for i in range(n) if any(
                vals[y] != vals[y[:i]+((y[i]+1) % 3,)+y[i+1:]] for y in words)]
            assert len(support) >= nonzero
            cases += 1
    print("Essential support inequalities", cases)


def prediction():
    # Identity representation, four controls, data addressed modulo 17.
    # Condition on the final address. Data values and their locations
    # among the erasures do not affect address posteriors in this example.
    m, q, b = 4, 17, 3
    n = m * (q + 1)
    paths = {}
    for x in product(range(3), repeat=m):
        paths[x] = tuple(sum(x[:j+1]) % q for j in range(m))
    exterior_errors = direct_errors = 0
    tested = 0
    for h in range(b+1):
        for hidden in combinations(range(m), h):
            groups = defaultdict(list)
            for x, path in paths.items():
                visible = tuple(x[i] for i in range(m) if i not in hidden)
                groups[visible, path[-1]].append(path)
            for group in groups.values():
                size = len(group)
                rows = [Counter(path[j] for path in group) for j in range(m)]
                # Ties are resolved by predicting absence.
                guess = [{a for a, v in hist.items() if 2*v > size} for hist in rows]
                loss = sum(min(v, size-v) for hist in rows for v in hist.values())
                actual = sum(len(guess[j] ^ {path[j]}) for path in group for j in range(m))
                assert actual == loss
                exterior_errors += comb(m*q - 1, b-h) * loss
                for j, hist in enumerate(rows):
                    for a in range(q):
                        # Hide b+1 coordinates including this data target.
                        # Other hidden data are arbitrary and invisible to the address law.
                        direct_errors += comb(m*q - 1, b-h) * min(hist[a], size-hist[a])
                # Check the coverage inequality with the observed deviations.
                start = m//2
                covered = sum(hist[a] for hist, predicted in zip(rows[start:], guess[start:])
                              for a in predicted)
                deviation = sum(abs(q*hist[a] - size) for hist in rows[start:]
                                for a in range(q))
                capacity = sum(map(len, guess[start:]))
                assert 2*q*covered <= 2*capacity*size + deviation
                assert (m-start)*size - covered <= loss
                tested += 1
    e1 = Fraction(exterior_errors, len(paths)*comb(n, b)*(n-b))
    e2 = Fraction(direct_errors, len(paths)*comb(n, b+1)*(b+1))
    assert e1 == e2 and e1 > 0
    print("Conditional coverage groups", tested, "mean bit prediction error", e1)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    denominators()
    essential()
    prediction()
