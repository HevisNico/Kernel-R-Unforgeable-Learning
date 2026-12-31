"""Exact small-probe checks for the number of frames needed on K4.

Run with Python 3, with assertions enabled. Only the standard library is used.
The first calculation enumerates one-frame report words. The second computes
all two-frame sign moments directly from the latent two-time laws and inverts
the Walsh transform to check the full probability table.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod


# Vertex numbers 0, 1, 2, 3 here correspond to 1, 2, 3, 4 in the text.
EDGES = ((0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3))
N = 4
M = len(EDGES)
CYCLE_RANK = M - N + 1
BITS = (0, 1)


def information_scale(prior, channel):
    """Verify both balance conditions and evaluate kappa from its definition."""
    assert sum(prior.values()) == 1 and min(prior.values()) > 0
    table = {(x, z): channel(x, z) for x in prior for z in prior}
    for row in table.values():
        assert sum(row) == 1 and min(row) >= 0
    letters = range(len(next(iter(table.values()))))
    mu = [sum(prior[x] * prior[z] * row[y] for (x, z), row in table.items())
          for y in letters]
    assert min(mu) > 0
    for x in prior:
        for y in letters:
            assert sum(prior[z] * table[x, z][y] for z in prior) == mu[y]
            assert sum(prior[z] * table[z, x][y] for z in prior) == mu[y]
    assert len(set(mu)) == 1
    return sum(prior[x] * prior[z] * row[y] ** 2 / mu[y]
               for (x, z), row in table.items() for y in letters)


def one_frame():
    """A fresh bit and a second hidden difference give the same entire law."""
    states = tuple(product(BITS, repeat=3))
    prior = {x: F(1, len(states)) for x in states}
    letters = tuple(product(BITS, repeat=2))

    def report(x, z):
        return x[0] ^ z[0], x[1] ^ z[2]

    def fresh_channel(x, z):
        return tuple(F(int(a == (x[0] ^ z[0])), 2) for a, _ in letters)

    def hidden_channel(x, z):
        return tuple(int(y == report(x, z)) for y in letters)

    k_fresh = information_scale(prior, fresh_channel)
    k_hidden = information_scale(prior, hidden_channel)
    assert (k_fresh, k_hidden) == (2, 4)
    # A common quotient difference would have identical row and column
    # equivalences. These two source rows coincide but the columns differ.
    x, y = (0, 0, 0), (0, 0, 1)
    assert all(report(x, z) == report(y, z) for z in states)
    assert any(report(z, x) != report(z, y) for z in states)

    # Model A uses only the first latent bit, so the two unused bits integrate out.
    fresh = Counter()
    for g in product(BITS, repeat=N):
        for noise in product(BITS, repeat=M):
            word = tuple((g[i] ^ g[j], noise[e]) for e, (i, j) in enumerate(EDGES))
            fresh[word] += 1
    hidden = Counter(tuple(report(x[i], x[j]) for i, j in EDGES)
                     for x in product(states, repeat=N))
    n_fresh, n_hidden = sum(fresh.values()), sum(hidden.values())
    assert set(fresh) == set(hidden)
    assert all(fresh[w] * n_hidden == hidden[w] * n_fresh for w in fresh)
    assert (n_fresh, n_hidden, len(hidden)) == (1024, 4096, 512)
    assert set(fresh.values()) == {2} and set(hidden.values()) == {8}
    # Six uniform four-letter marginals and a uniform joint law on 2**9 words.
    total_correlation = 2 * M - 9
    assert total_correlation == CYCLE_RANK
    print("One frame on K4")
    print(f"  Checked {n_fresh} fresh-bit draws and {n_hidden} hidden assignments.")
    print(f"  The laws agree on {len(hidden)} supported words, each of mass 1/512.")
    print(f"  Total correlation is {total_correlation} bits. Kappa is {k_fresh} versus {k_hidden}.")


def two_frame_moments(rho, m, amplitude):
    """Sum over 25 two-time histories at each vertex, keeping the refresh term."""
    prior = {(0, 0): 1 - 2 * m, (1, 0): m / 2, (-1, 0): m / 2,
             (0, 1): m / 2, (0, -1): m / 2}

    def channel(x, z):
        mean = amplitude * x[0] * z[1]
        return (1 + mean) / 2, (1 - mean) / 2

    kappa = information_scale(prior, channel)
    assert kappa == 1 + (amplitude * m) ** 2
    histories = {(x, z): prior[x] * (rho * int(x == z) + (1 - rho) * prior[z])
                 for x in prior for z in prior}
    assert len(histories) == 25 and sum(histories.values()) == 1
    # Exponents are out-degree and in-degree in frame 0, then in frame 1.
    local = {}
    for a, b, c, d in product(range(3), repeat=4):
        local[a, b, c, d] = sum(
            weight * x[0] ** a * x[1] ** b * z[0] ** c * z[1] ** d
            for (x, z), weight in histories.items())

    moments = []
    for mask in range(1 << (2 * M)):
        powers = [[0] * 4 for _ in range(N)]
        for t in (0, 1):
            for e, (i, j) in enumerate(EDGES):
                if mask & (1 << (t * M + e)):
                    powers[i][2 * t] += 1
                    powers[j][2 * t + 1] += 1
        # Conditional independence supplies one amplitude per selected report.
        moments.append(amplitude ** bin(mask).count("1") *
                       prod(local[tuple(p)] for p in powers))
    return kappa, moments


def invert_walsh(moments):
    """Index a word by its negative signs. Recover its probability exactly."""
    values = list(moments)
    stride = 1
    while stride < len(values):
        for start in range(0, len(values), 2 * stride):
            for i in range(start, start + stride):
                j = i + stride
                values[i], values[j] = values[i] + values[j], values[i] - values[j]
        stride *= 2
    law = [value / len(values) for value in values]
    assert min(law) >= 0 and sum(law) == 1
    return law


def two_frames():
    k1, w1 = two_frame_moments(F(1, 2), F(1, 6), F(3, 4))
    k2, w2 = two_frame_moments(F(1, 3), F(3, 8), F(1, 2))
    assert (k1, k2) == (F(65, 64), F(265, 256))
    assert w1 == w2 and len(w1) == 4096
    law1, law2 = invert_walsh(w1), invert_walsh(w2)
    assert law1 == law2 and min(law1) > 0
    assert all(sum(law1[i::1 << M]) == F(1, 1 << M) for i in range(1 << M))
    counts = Counter(w1)
    assert counts[0] == 4081
    print("Two frames on the same K4")
    print(f"  All {len(w1)} Walsh moments and {len(law1)} probabilities agree.")
    print("    Moment value  Count")
    for value, count in sorted(counts.items()):
        print(f"    {str(value):>12}  {count:4d}")
    print(f"  Kappa is {k1} versus {k2}.")


if __name__ == "__main__":
    one_frame()
    two_frames()
