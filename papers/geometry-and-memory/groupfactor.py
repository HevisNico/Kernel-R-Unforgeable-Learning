"""Finite checks for the readable group quotient and path mixing.

Rows are source states. A report y is drawn from Q(y | z x^-1).
The posterior transition matrices P_y move row distributions forward.
No random sampling or network access is used.
"""
from itertools import permutations, product
from math import sqrt

import numpy as np


def group(order):
    """Return left multiplication and inverse tables for C2, C4 or S3."""
    q = order
    if q in (2, 4):
        mul = np.add.outer(np.arange(q), np.arange(q)) % q
    else:
        assert q == 6
        elements = list(permutations(range(3)))
        mul = np.array([[elements.index(tuple(a[i] for i in b))
                         for b in elements] for a in elements])
    inv = (mul == 0).argmax(axis=1)
    assert (mul[inv, np.arange(q)] == 0).all()
    return mul, inv


def classes(labels):
    return np.eye(max(labels) + 1)[labels]


def cases():
    yield "C2 clean", np.eye(2), 2
    yield "C2 erasure", np.array([[.5, 0, .5], [0, .5, .5]]), 1
    yield "C2 flip", np.array([[.75, .25], [.25, .75]]), 1
    yield "C4 parity", classes([0, 1, 0, 1]), 2
    yield "S3 split", np.kron(np.eye(6), [[.25, .75]]), 6
    yield "S3 parity", classes([0, 1, 1, 0, 0, 1]), 2
    # In lexicographic order element 1 swaps the last two coordinates.
    # Only the identity and this one transposition share a letter.
    yield "S3 pair", classes([0, 0, 1, 2, 3, 4]), 1


def closure(generators, mul):
    found = {0} | set(generators)
    while True:
        new = {mul[x, y] for x in found for y in found} - found
        if not new:
            return found
        found.update(new)


def kernel(Q, mul, inv):
    q = len(Q)
    ambiguity = {mul[inv[d], e] for d, e in product(range(q), repeat=2)
                 if Q[d] @ Q[e] > 0}
    conjugates = {mul[mul[inv[g], a], g] for a in ambiguity for g in range(q)}
    N = closure(conjugates, mul)
    return len(closure(ambiguity, mul)), N


def partitions(size):
    """All set partitions, encoded by first appearance of each block."""
    if size == 1:
        yield (0,)
        return
    for shorter in partitions(size - 1):
        for i in range(max(shorter) + 2):
            yield shorter + (i,)


def check_all_partitions(P, same, r):
    # Independently search for the finest partition on which every
    # observed letter transports blocks by an exact permutation.
    arcs = [list(zip(*np.nonzero(p))) for p in P]
    best = 0
    for part in partitions(len(same)):
        k = max(part) + 1
        if all(len({(part[i], part[j]) for i, j in edges}) == k for edges in arcs):
            # Each transition has full row and column support in aggregate.
            # Exactly k block pairs therefore describe a permutation.
            assert np.all(~same | np.equal.outer(part, part))
            best = max(best, k)
    assert best == r


def contraction(P, mu, projection, length):
    gram = np.zeros_like(projection)
    for word in product(range(len(P)), repeat=length):
        M = np.eye(len(projection))
        weight = 1.
        for y in word:
            M = M @ P[y]
            weight *= mu[y]
        gram += weight * M @ M.T
    return max(0., np.linalg.eigvalsh(gram - projection)[-1])


def explicit_words(P, mu, projection, length):
    """Direct enumeration of word posteriors and quotient-invariant mass."""
    q = len(projection)
    frobenius = accuracy = total = 0.
    residual = np.zeros((q, q))
    for word in product(range(len(P)), repeat=length):
        M = np.eye(q)
        weight = 1.
        for y in word:
            M = M @ P[y]
            weight *= mu[y]
        target = projection @ M
        assert np.allclose(target, M @ projection)
        assert np.allclose(np.sort(target), np.sort(projection))
        total += weight
        accuracy += weight * M.max(axis=1).mean()
        frobenius += weight * np.square(M).sum()
        # The likelihood given a fixed endpoint pair is q * weight * M.
        # Remove the minimum within each target block for each source.
        floor = np.stack([M[:, row > 0].min(axis=1) for row in projection], axis=1)
        assert np.allclose(projection @ floor, floor)
        residual += q * weight * (M - floor)
    assert abs(total - 1) < 1e-10
    return frobenius, accuracy, residual.max()


def check(name, Q, expected):
    q = len(Q)
    mul, inv = group(q)
    ordinary, N = kernel(Q, mul, inv)
    r = q // len(N)
    assert r == expected
    # difference[x,z] = z x^-1
    difference = mul[np.arange(q)[None, :], inv[:, None]]
    same = np.isin(difference, list(N))
    projection = same.astype(float) / len(N)
    assert np.allclose(projection @ projection, projection)
    mu = Q.mean(axis=0)
    assert np.allclose(Q.sum(axis=1), 1) and np.all(mu > 0)
    P = (Q[difference] / (q * mu)).transpose(2, 0, 1)
    assert np.allclose(P.sum(axis=1), 1) and np.allclose(P.sum(axis=2), 1)
    check_all_partitions(P, same, r)
    one = contraction(P, mu, projection, 1)
    two = contraction(P, mu, projection, 2)
    assert two < 1 - 1e-10
    if name == "S3 pair":
        assert ordinary == 2 and len(N) == 6 and abs(one - 1) < 1e-10

    # Start two conditionally independent chains at each common state.
    # The unnormalized probability of meeting is the mean squared
    # Frobenius norm. This evaluates all path lengths without sampling.
    T = sum(w * np.kron(p, p) for w, p in zip(mu, P))
    diagonal = np.eye(q).ravel()
    joint = diagonal.copy()
    previous = float(q)
    columns = []
    for length in range(1, 1025):
        joint = joint @ T
        mean = float(joint @ diagonal)
        error = mean - r
        assert -1e-10 <= error <= (q - r) * two**(length // 2) + 1e-10
        assert mean <= previous + 1e-10
        previous = mean
        if length <= 3:
            direct, acc, residual = explicit_words(P, mu, projection, length)
            assert abs(direct - mean) < 1e-10
            assert -1e-10 <= acc - r/q <= sqrt(max(0., error/q)) + 1e-10
            assert residual <= sqrt(max(0., 2*q*error)) + 1e-10
        if name == "C2 erasure":
            assert abs(error - .5**length) < 1e-10
        if name == "C2 flip":
            assert abs(error - .25**length) < 1e-10
        if length in (1, 2, 16, 1024):
            columns.append(mean)
    assert abs(previous - r) < 1e-10
    score = (r - 1)/(q - 1)
    print(f"{name:<12} {ordinary:1} {len(N):1} {r:1} {score:.3f} {one:.5f} {two:.5f}",
          *(f"{v:.6f}" for v in columns))


if __name__ == "__main__":
    print("A is the raw ambiguity subgroup. N is its normal closure.")
    print("r counts quotient states. s is the normalized quotient score.")
    print("c1 and c2 are squared-norm contraction factors off the quotient.")
    print("F(L) averages the squared Frobenius norm over report words of length L.")
    print("Channel      A N r   s     c1      c2       F(1)     F(2)     F(16)   F(1024)")
    for case in cases():
        check(*case)
    print("All state partitions checked for every channel.")
    print("Direct words through length 3 agree with the two-chain calculation.")
    print("All 7168 contraction and monotonicity checks passed.")
