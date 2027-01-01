"""Finite checks for the one- and two-branch channels and auxiliary law.

Run with Python 3.10+ and no dependencies. All probabilities are rational.
KL comparisons use rational log bounds. Only the displayed values are rounded.
"""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod


SIGNS = (-1, 1)
A = F(1, 5)
D = 4
WORDS = tuple(product(SIGNS, repeat=D))


@cache
def log_bounds(x):
    """Bound log(x) by the atanh series and a geometric tail."""
    y = (x - 1) / (x + 1)
    n = 24
    s = 2 * sum(y**i / i for i in range(1, 2*n, 2))
    tail = 2 * abs(y)**(2*n + 1) / ((2*n + 1) * (1 - y*y))
    return s - tail, s + tail


def kl(rows):
    """Enclose D(Q || P) for pairs of masses (q, p)."""
    lo = hi = F(0)
    for q, p in rows:
        left, right = log_bounds(q / p)
        lo += q * left
        hi += q * right
    return lo, hi


def channel(branches, length):
    # Both leaves share the first L-1 steps. Only the last noises differ.
    r = A**length
    sigma, score = {}, {}
    for w in product(SIGNS, repeat=branches):
        den = 1 if branches == 1 else 1 + A*A*prod(w)
        sigma[w] = F(den, 2**branches)
        score[w] = r * sum(w) / den
    assert sum(sigma.values()) == 1
    assert sum(sigma[w] * score[w] for w in sigma) == 0
    for u in SIGNS:
        law = Counter()
        for noise in product(SIGNS, repeat=length-1+branches):
            parent = u * prod(noise[:length-1])
            w = tuple(parent * e for e in noise[length-1:])
            law[w] += prod((1 + A*e) / 2 for e in noise)
        assert law == {w: sigma[w] * (1 + u*score[w]) for w in sigma}
    info = sum(sigma[w] * score[w]**2 for w in sigma)
    tau = max(map(abs, score.values()))
    assert info == (r*r if branches == 1 else 2*r*r / (1 + A*A))
    assert tau == (r if branches == 1 else 2*r / (1 + A*A))
    assert 2*tau < 1
    return sigma, score, info, tau


def message(u):
    return int(sum(u) > 0)  # One bit, with ties sent to zero.


def compression():
    sizes = Counter(map(message, WORDS))
    assert sizes == {0: 11, 1: 5}
    biases = {}
    for u in WORDS:
        z = []
        for i in range(D):
            cell = [v for v in WORDS if message(v) == message(u) and v[:i] == u[:i]]
            z.append(F(sum(v[i] for v in cell), len(cell)))
        # Chain rule for the posterior density relative to uniform signs.
        assert prod(1 + x*t for x, t in zip(u, z)) == F(len(WORDS), sizes[message(u)])
        biases[u] = tuple(z)
    energy = sum(t*t for z in biases.values() for t in z) / len(WORDS)
    assert energy == F(1517, 1540)
    # Check sqrt(energy/d) < 1/2 and d F(1/2) < H(M) < log 2.
    # Exponentiate after multiplying by 16 to keep the entropy test rational.
    n = len(WORDS)
    exp_nh = F(n**n, prod(k**k for k in sizes.values()))
    assert energy < D * F(1, 2)**2
    assert F(27, 16)**n < exp_nh < 2**n  # exp(4 F(1/2)) = 27/16.
    return sizes, biases, energy


def check(branches, length, sizes, biases, energy):
    sigma, score, info, tau = channel(branches, length)
    factor = info / (2 * (1 - 4*tau*tau))
    counts = Counter(pair for u in WORDS for pair in zip(u, biases[u]))
    p, q = {}, {}
    joint_lo = joint_hi = F(0)
    for x, z in counts:
        p[x] = {w: sigma[w] * (1 + x*score[w]) for w in sigma}
        row = q[x, z] = {w: sigma[w] * (1 + (x-z)*score[w]) for w in sigma}
        assert min(row.values()) > 0 and sum(row.values()) == 1
        lo, hi = kl((row[w], p[x][w]) for w in sigma)
        assert 0 <= lo <= hi <= factor * z*z
        weight = F(counts[x, z], len(WORDS))
        joint_lo += weight * lo
        joint_hi += weight * hi
    for z in {z for _, z in counts}:
        for w in sigma:
            # Conditional on the message and hidden prefix, the next
            # auxiliary output has law sigma even for a deterministic bit.
            assert sum((1 + x*z) * q[x, z][w] / 2 for x in SIGNS
                       if (x, z) in counts) == sigma[w]

    # Compute both observed laws by marginalizing every hidden word.
    observed = []
    for out in product(sigma, repeat=D):
        intact, auxiliary = Counter(), Counter()
        for u in WORDS:
            m = message(u)
            intact[m] += prod(p[x][w] for x, w in zip(u, out)) / len(WORDS)
            auxiliary[m] += prod(q[x, z][w] for x, z, w in zip(u, biases[u], out)) / len(WORDS)
        base = prod(sigma[w] for w in out)
        assert sum(intact.values()) == base
        for m in sizes:
            assert auxiliary[m] == F(sizes[m], len(WORDS)) * base
            observed.append((auxiliary[m], intact[m]))
    assert sum(qw for qw, _ in observed) == sum(pw for _, pw in observed) == 1
    lo, hi = kl(observed)
    assert 0 < lo <= hi <= joint_lo <= joint_hi <= factor * energy
    print(f"{branches:4} {length:2} {str(info):>10} {float(hi):13.8g}"
          f" {float(joint_hi):13.8g} {float(factor * energy):13.8g}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    example = compression()
    print(f"a = {A}, d = {D}, b = 1, E sum z_i^2 = {example[2]}")
    print("arms  L          J   observed KL      joint KL         bound")
    for arms in (1, 2):
        for distance in (1, 2, 3):
            check(arms, distance, *example)
