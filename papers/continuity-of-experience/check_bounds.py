"""Deterministic numerical checks of the return lemma and Theorem C.

Requires NumPy. These small double-precision tests do not establish asymptotics.
"""

from itertools import product

import numpy as np


def words(k):
    return np.array(list(product((0, 1), repeat=k)), dtype=int)


def hamming(x, y):
    return (x[:, None, :] != y[None, :, :]).sum(axis=2)


def kl(p, q):
    nonzero = p > 0
    return np.sum(p[nonzero] * (np.log(p[nonzero]) - np.log(q[nonzero])))


def compositions(total, size):
    if size == 1:
        yield (total,)
    else:
        for i in range(total + 1):
            for rest in compositions(total - i, size - 1):
                yield (i,) + rest


def check_returns():
    # A nonlinear adaptive forest and a nondegenerate posterior at every word.
    tape = words(4)
    a, b, c, d = tape.T
    out = np.column_stack([a, np.where(a, b, c), np.where(a, d, b), d])
    cube = (hamming(tape, tape) == 1) / 4.0
    alphabet, indices = np.unique(out, axis=0, return_inverse=True)
    indices = indices.ravel()
    dist = hamming(out, out)
    cost = 1 + 2 + 2 + 1
    influence = (cube * dist).sum(axis=1).mean() * 4
    assert influence <= cost + 1e-12
    errors = hamming(out, words(4))
    posterior = 0.25**errors * 0.75**(4 - errors)
    root = np.sqrt(posterior)
    assert np.allclose(posterior.sum(axis=1), 1)
    count, largest = 0, 0.0
    for mask in range(1, 1 << len(alphabet)):
        good = np.flatnonzero((mask >> indices) & 1)
        other = np.setdiff1d(np.arange(len(tape)), good)
        ret = cube[np.ix_(good, good)].copy()
        if len(other):
            # Solve the Dirichlet problem off the retained set.
            ret += cube[np.ix_(good, other)] @ np.linalg.solve(
                np.eye(len(other)) - cube[np.ix_(other, other)],
                cube[np.ix_(other, good)],
            )
        assert np.allclose(ret.sum(1), 1) and np.allclose(ret, ret.T)
        mean = posterior[good].mean(axis=0)
        info = sum(kl(row, mean) for row in posterior[good]) / len(tape)
        squared = ((root[good, None, :] - root[None, good, :]) ** 2).sum(axis=2)
        energy = 4.0 / (2 * len(tape)) * (ret * squared).sum()
        length = 4.0 / len(tape) * (ret * dist[np.ix_(good, good)]).sum()
        assert info <= energy + 1e-11 and length <= influence + 1e-11
        if energy > 1e-10:
            largest = max(largest, info / energy)
        count += 1
    assert count == 4095
    print(f"Return lemma, {len(alphabet)} words and {count} nonempty subsets.")
    print(f"Reads {cost}, total influence {influence:.1f}.")
    print(f"Largest information / energy ratio {largest:.9f}.")


def check_contraction():
    # Two independent fair bits each feed two of the three pre-noise outputs.
    code = np.array([[i, j, i ^ j] for i, j in product((0, 1), repeat=2)])
    p = 0.25
    d = hamming(code, words(3))
    noise = p**d * (1 - p)**(3 - d)
    nu = np.ones(4) / 4
    pi = nu @ noise
    assert not np.allclose(pi, np.ones(8) / 8)
    kernel = (nu[:, None] * noise).T / pi[:, None]
    transition = kernel @ noise
    assert np.allclose(kernel.sum(1), 1) and np.allclose(pi @ kernel, nu)
    assert np.allclose(pi @ transition, pi)
    basic = 1 - (2 * p)**2
    improved = 1 - (4 * p * (1 - p))**2
    assert improved <= basic
    print(f"Equation (4) factor {basic:.4f}, erasure comparison {improved:.4f}.")
    count, worst = 0, 0.0
    for weights in compositions(6, 8):
        xi = np.array(weights) / 6
        initial = kl(xi, pi)
        mid = kl(xi @ kernel, nu)
        after = kl(xi @ transition, pi)
        assert after <= improved * mid + 1e-11 and mid <= initial + 1e-11
        if initial > 1e-10:
            worst = max(worst, after / initial)
        count += 1
    assert count == 1716
    print(f"Full update, {count} inputs. Largest observed ratio {worst:.9f}.")
    count, worst = 0, 0.0
    for weights in compositions(13, 4):
        xi = np.array(weights) / 13
        initial = kl(xi, nu)
        after = kl(xi @ noise, pi)
        assert after <= improved * initial + 1e-11
        if initial > 1e-10:
            worst = max(worst, after / initial)
        count += 1
    assert count == 560
    print(f"Noise only, {count} inputs. Largest observed ratio {worst:.9f}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active.")
    check_returns()
    check_contraction()
