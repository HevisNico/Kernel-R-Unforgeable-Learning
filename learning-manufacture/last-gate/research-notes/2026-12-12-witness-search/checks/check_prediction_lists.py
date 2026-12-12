"""Finite checks for sparse pivots, certificates and common prediction lists."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from random import Random

import numpy as np

from check_prediction import group

MUL = group()
Q = len(MUL)
L = np.eye(Q, dtype=np.int64)[MUL].transpose(0, 2, 1)
# The centering projector is scaled by Q for exact arithmetic.
P = Q * np.eye(Q, dtype=np.int64) - 1


def matrix(x):
    return np.tensordot(x, L, axes=1)


def convolution(x, y):
    result = np.zeros(Q, dtype=np.int64)
    np.add.at(result, MUL, (x[:, None] * y[None, :]))
    return result


def counts(values):
    return np.bincount(values, minlength=Q).astype(np.int64)


def check_matrices():
    for i in range(Q):
        assert np.array_equal(L[i] @ L, L[MUL[i]])
        assert np.array_equal(L[i] @ P, P @ L[i])
    print("Ordered products", Q**2)

    rng = Random(8303)
    for _ in range(120):
        size = rng.randrange(7, 14)
        word = list(range(Q)) + [rng.randrange(1, Q) for _ in range(30)]
        middle = counts(rng.sample(word, size))
        left = counts(rng.sample(word, 7))
        right = counts(rng.sample(word, 8))
        check_cut(left, middle, right)
        v = np.linalg.matrix_power(matrix(middle), 7) @ P @ matrix(right)
        assert not v.sum(axis=0).any()
        x = L[word] @ v
        n = len(word)
        p = word.count(0)
        observed = n * x[np.array(word) == 0].sum(axis=0) - p * x.sum(axis=0)
        expected = p * (n * np.eye(Q, dtype=np.int64) - matrix(counts(word))) @ v
        assert np.array_equal(observed, expected)
    print("Unsigned cuts and covariance 120")
    check_isolation(rng)

    rng = Random(1417)
    for _ in range(100):
        indices = [rng.randrange(Q) for _ in range(13)]
        weights = [rng.choice((-1, 0, 1)) for _ in indices]
        middle = np.zeros(Q, dtype=np.int64)
        np.add.at(middle, indices, weights)
        left = counts([rng.randrange(Q) for _ in range(6)])
        right = counts([rng.randrange(Q) for _ in range(6)])
        check_cut(left, middle, right)
    print("Signed cuts and traces 100")


def check_cut(left, middle, right):
    m = matrix(middle)
    assert np.trace(m @ P) == Q * (Q * middle[0] - sum(middle))
    values = left
    for _ in range(7):
        values = convolution(values, middle)
    expected = matrix(convolution(values, right)) @ P
    actual = matrix(left) @ np.linalg.matrix_power(m, 7) @ P @ matrix(right)
    assert np.array_equal(actual, expected)


def check_isolation(rng):
    for _ in range(500):
        edges = []
        for _ in range(100):
            middle = set(rng.sample(range(80), 7))
            a = b = -1
            while a < 0 or a in middle:
                a = rng.randrange(2500)
            while b < 0 or b in middle or b == a:
                b = rng.randrange(2500)
            edges.append((a, b, rng.randrange(Q)))
        left = [a for a, _, _ in edges]
        right = [b for _, b, _ in edges]
        isolated = [e for e in edges if left.count(e[0]) == right.count(e[1]) == 1]
        letter = max(range(Q), key=lambda x: sum(g == x for _, _, g in isolated))
        pairs = [e for e in isolated if e[2] == letter]
        first = {a for a, _, _ in pairs}
        last = {b for _, b, _ in pairs}
        assert pairs == [e for e in edges if e[0] in first and e[1] in last]
        assert len(pairs) * Q >= len(isolated)
    print("Isolated endpoint cuts 500")


def check_cells():
    # Zero denotes any visit to the forbidden set or pivot cell.
    cases = 0
    for pattern in combinations_with_replacement(range(10), 9):
        visits = pattern.count(0)
        repeats = sum(max(0, pattern.count(i) - 1) for i in range(1, 10))
        singletons = sum(pattern.count(i) == 1 for i in range(1, 10))
        if singletons < 5:
            assert visits >= 5 or (repeats >= 1 and visits >= 3) or repeats >= 2
        cases += 1
    for n in range(1, 10):
        assert 60 * sum(4**i * 64**(n-i-1) for i in range(n)) == 64**n - 4**n
    print("Cell patterns", cases, "decoding lengths 9")


def check_gain():
    # The hidden targets have denominator 60 and predictions denominator 2.
    cases = passing = 0
    for n, s in [(4, 1), (4, 2), (5, 3)]:
        for f in product((59, -1), repeat=n):
            for w in product(range(-2, 3), repeat=n):
                norm = Fraction(sum(x*x for x in w), 4)
                score = Fraction(sum(x*y for x, y in zip(f, w)), 120)
                cases += 1
                assert 2*score - norm == 2*(score - norm/4) - norm/2
                if 2*score - norm >= Fraction(s, 2):
                    passing += 1
                    assert s*score/(s + norm) >= Fraction(s, 4)
                    assert norm*s**2/(s + norm)**2 <= Fraction(s, 4)
    print("Gain configurations", cases, "passing", passing)


def quadratic_key(x):
    bits = [(x >> j) & 1 for j in range(4)]
    values = [1] + bits + [u*v for u, v in combinations(bits, 2)]
    return sum(bit << j for j, bit in enumerate(values))


def binary_rank(rows):
    basis = {}
    for value in rows:
        while value:
            pivot = value.bit_length()
            if pivot not in basis:
                basis[pivot] = value
                break
            value ^= basis[pivot]
    return len(basis)


def check_hashes():
    cases = 0
    for h in range(1, 5):
        for keys in combinations(range(16), h):
            assert binary_rank(map(quadratic_key, keys)) == h
            cases += 1
    print("Four-wise sign ranks", cases)

    rng = Random(922)
    bits = np.array([[x >> i & 1 for i in range(3)] for x in range(8)])
    linear = np.column_stack([np.ones(8, dtype=int), bits])
    features = np.column_stack([linear] + [bits[:, i]*bits[:, j]
                                           for i, j in combinations(range(3), 2)])
    signs = 1 - 2 * (features @ np.array(list(product(range(2), repeat=7))).T % 2)
    buckets = linear @ np.array(list(product(range(2), repeat=4))).T % 2
    hashes = [np.eye(4, dtype=np.int64)[2*buckets[:, a] + buckets[:, b]]
              for a, b in product(range(16), repeat=2)]
    for h in range(1, 9):
        for _ in range(5):
            weights = np.array([rng.randint(1, 20) if i < h else 0 for i in range(8)])
            target = weights * np.array([rng.choice([59, -1]) for _ in range(8)])
            total = sum(np.abs((target[:, None]*signs).T @ table).sum() for table in hashes)
            # Both sides of the correlation bound have been multiplied by Q.
            cor = Fraction(int(total), int(weights.sum()) * len(hashes) * signs.shape[1])
            assert cor**2 >= Fraction(1, 3) / (1 + Fraction(h-1, 4))
    print("Weighted laws 40 hashes", len(hashes), "signs", signs.shape[1])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_cells()
    check_matrices()
    check_gain()
    check_hashes()
