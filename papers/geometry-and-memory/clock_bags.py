"""Exact checks and a seeded experiment on recovery of the frame order.

The decoder receives only shuffled histograms. Each bag has the same size
in the simulation. The exact calculation also covers unequal bag sizes.
"""
from fractions import Fraction as F
from math import comb
import numpy as np


def matching(m, alpha):
    """Enumerate the two-frame count law for m disjoint fair parity edges.

    Each hidden bit has correlation rho across the two times. Each parity bit
    is fair and has correlation alpha = rho^2. Given the first count k, the
    second count is the sum of k possible survivors and m-k possible gains.
    """
    stay = (1 + alpha) / 2
    a, d = stay.numerator, stay.denominator
    weights = [a**r * (d-a)**(m-r) for r in range(m+1)]
    denom = d**m
    binom = [comb(m, k) for k in range(m+1)]
    moment, chi_plus_one = 0, F(0)
    for k in range(m+1):
        row = []
        for j in range(m+1):
            # r of k ones stay one, and j-r of m-k zeros flip.
            p = sum(comb(k, r) * comb(m-k, j-r) * weights[m-k-j+2*r]
                    for r in range(max(0, j+k-m), min(k, j)+1))
            row.append(p)
            moment += binom[k] * p * (j-k)**2
            chi_plus_one += F(binom[k] * p*p, binom[j] * denom**2)
        assert sum(row) == denom
    # Squared distance of the two-coordinate histograms, divided by m.
    assert F(2*moment, m * 2**m * denom) == 1-alpha
    assert chi_plus_one == sum(alpha**(2*r) for r in range(m+1))
    assert chi_plus_one < 1 / (1-alpha**2)


def partitions(n):
    """All set partitions, with each bag represented by a bit mask."""
    if n == 0:
        yield ()
        return
    last = 1 << (n-1)
    for p in partitions(n-1):
        yield p + (last,)
        for i, bag in enumerate(p):
            yield p[:i] + (bag | last,) + p[i+1:]


def bag_means(lag):
    """Two triangles with one shared site. Sum over all pairs of hidden states."""
    edges = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]
    n, m = 5, len(edges)
    states = range(1 << n)
    # Swap the names of the two reports in three of the six columns.
    words = [sum((((x >> u) ^ (x >> v)) & 1) << i
                 for i, (u, v) in enumerate(edges)) ^ 0b010011 for x in states]
    c = F(2, 3)**lag
    p = (1+c)/2
    a, d = p.numerator, p.denominator
    weights = [a**(n-h) * (d-a)**h for h in range(n+1)]
    means = {}
    for bag in range(1, 1 << m):
        count = [(w & bag).bit_count() for w in words]
        total = sum(weights[(x ^ y).bit_count()] * (count[x]-count[y])**2
                    for x in states for y in states)
        means[bag] = F(2 * total, bag.bit_count() * 2**n * d**n)
    checked = 0
    for part in partitions(m):
        assert sum(means[b] for b in part) == len(part) * (1-c*c)
        checked += 1
    assert checked == 203
    return checked


def shuffled_cycle(rng, frames, edges):
    """Independent stationary fair bits on a cycle, retention 3/4."""
    # A redraw flips the old fair bit with probability 1/2.
    flips = rng.random((frames, edges)) < 1/8
    flips[0] = rng.integers(0, 2, size=edges)
    x = np.bitwise_xor.accumulate(flips.astype(np.uint8), axis=0)
    signs = x ^ np.roll(x, 1, axis=1)
    signs ^= rng.integers(0, 2, size=edges, dtype=np.uint8)
    order = rng.permutation(frames)
    return signs[order][:, rng.permutation(edges)], order


def read(ones, size, frequencies):
    """Prim's algorithm using one uniform frequency per bag, shared by rows."""
    n = len(ones)
    # The other binary count differs by a sign and a constant offset.
    phase = ones * frequencies / np.sqrt(float(size))
    a, b = np.cos(phase), np.sin(phase)
    costs = ones.shape[1] - (a @ a.T + b @ b.T)
    costs = np.round(costs, 9)  # Make numerical ties reproducible.
    used = np.zeros(n, dtype=bool)
    used[0] = True
    minimum = costs[0].copy()
    parent = np.zeros(n, dtype=int)
    tree = []
    for _ in range(n-1):
        v = int(np.argmin(np.where(used, np.inf, minimum)))
        tree.append((v, int(parent[v])))
        used[v] = True
        better = costs[v] < minimum
        minimum[better] = costs[v, better]
        parent[better] = v
    return tree


def study():
    rng = np.random.default_rng(20261230)
    generator = np.random.default_rng(4137)
    frames, edges, runs = 96, 8192, 16
    bags = (1, 4, 16, 64, 256, 1024, 2048, 8192)
    scores = {b: [] for b in bags}
    for _ in range(runs):
        data, order = shuffled_cycle(rng, frames, edges)
        for b in bags:
            # Nested bags use precisely the same movie in each comparison.
            obs = data.reshape(frames, b, -1).sum(axis=2)
            tree = read(obs, edges//b, generator.random(b))
            hits = sum(abs(int(order[i])-int(order[j])) == 1 for i, j in tree)
            scores[b].append(hits)
    total = runs * (frames-1)
    print(f"Seeded cycle, {edges} edges, {frames} shuffled frames, {runs} runs.")
    print(" Bags    Size     Adjacent pairs     Exact paths")
    for b in bags:
        exact = scores[b].count(frames-1)
        print(f"{b:5}   {edges//b:5}      {sum(scores[b]):4}/{total}           {exact:2}/{runs}")
    assert max(scores[1]) < frames-1
    assert min(scores[edges]) == frames-1


if __name__ == "__main__":
    assert __debug__, "Run with assertions enabled."
    checked = 0
    for m in (1, 2, 3, 4, 8, 16, 32, 64):
        for rho in (F(1, 2), F(2, 3), F(3, 4)):
            matching(m, rho**2)
            checked += 1
    print(f"Exact matching count laws, chi-square and distance identities: {checked}.")
    checks = sum(bag_means(t) for t in (1, 2, 3))
    print(f"Exact bag distances on two joined triangles: {checks} partition/lag cases.")
    study()
