"""Finite tests for gains and coupled exponential clocks.

Each trial uses one shared array of private clocks across all vertices.
The owner is a source index, so distinct owners disagree in this check
even if their fresh symbols could coincide. Uses NumPy and SciPy.
"""
from itertools import combinations

import numpy as np
from scipy.optimize import minimize

TRIALS, BATCH = 32768, 256
TOL, SAMPLE_TOL = 3e-7, 0.02


def cycle(n):
    return [(v, (v+1) % n) for v in range(n)]


def examples():
    # Name, order, simple edges, step strength, propagation depth.
    yield 'isolate', 1, [], .15, 5
    yield 'pair+isolate', 3, [(0, 1)], .20, 4
    yield 'star', 7, [(0, v) for v in range(1, 7)], .12, 8
    yield 'cycle', 13, cycle(13), .08, 12
    yield 'tree', 15, [((i-1)//2, i) for i in range(1, 15)], .19, 7
    blocks = list(combinations(range(6), 2)) + list(combinations(range(6, 12), 2))
    yield 'bridge', 14, blocks + [(0, 6)], .11, 12
    yield 'circulant', 23, cycle(23) + [(i, (i+5) % 23) for i in range(23)], .06, 18


def gain(adjacency, g, depth):
    """Minimize the box objective without imposing the identity under test."""
    n = len(adjacency)
    degrees = adjacency.sum(axis=1)
    degree = max(1, degrees.max())
    walk = np.eye(n) - (np.diag(degrees) - adjacency)/(2*degree)
    m = 2*depth + 1

    def objective(x):
        matrix = walk + g*np.diag(x)
        moment = np.linalg.matrix_power(matrix, 2*depth)
        value = (np.trace(moment @ matrix)/(2*depth+1)/g
                 + .5*np.dot(1-x, 1-x))
        return value, np.diag(moment) + x - 1

    fit = minimize(objective, np.zeros(n), method='L-BFGS-B', jac=True,
                   bounds=[(0., 1.)]*n,
                   options={'ftol': 2e-15, 'gtol': 1e-12, 'maxiter': 500})
    assert fit.success, fit.message
    x = fit.x
    assert np.max(abs(x - np.clip(x-fit.jac, 0, 1))) < TOL
    matrix = walk + g*np.diag(x)
    rows = np.linalg.matrix_power(matrix, depth)
    squares = rows**2
    q = squares.sum(axis=1)
    assert np.all(q > 0) and q.max() <= 1+TOL
    assert np.max(abs(q + x - 1)) < TOL
    assert np.array_equal(x < TOL, degrees == 0)
    # The diagonal here combines recall and claiming one's own fresh symbol.
    kernel = squares + np.diag(x)
    assert kernel.min() >= 0
    assert np.max(abs(kernel - kernel.T)) < TOL
    for axis in (0, 1):
        assert np.max(abs(kernel.sum(axis=axis)-1)) < TOL
    # Moment inequality used at a putative zero gain.
    prev = np.linalg.matrix_power(matrix, depth-1)
    assert np.all((prev**2).sum(axis=1) <= q**((depth-1)/depth) + TOL)
    assert np.trace(matrix @ (rows @ rows)) <= n*(1+m*g/2)+TOL
    return rows, q, x, degree


def exact_disagreement(p, z, u, v):
    """Integrate over the clock of the common winner.

    p, z are probability rows. u, v are activation probabilities.
    A winner j can be common only if its clock lies below both deadlines.
    Conditional on this clock, every other clock must exceed two lower
    bounds. Independent exponential survival gives one elementary integral.
    """
    assert 0 < min(u, v) <= max(u, v) < 1  # Isolates have no tested edges.
    a, b = -np.log1p(-u), -np.log1p(-v)
    same = np.exp(-np.maximum(a*p, b*z).sum())  # Both recall.
    for j in np.flatnonzero((p > 0) & (z > 0)):
        rate = np.maximum(p/p[j], z/z[j]).sum()
        deadline = min(a*p[j], b*z[j])
        same += -np.expm1(-rate*deadline)/rate
    assert -TOL <= same <= 1+TOL
    return 1-same


def check(example, rng):
    name, n, edges, g, depth = example
    adjacency = np.zeros((n, n))
    for i, j in edges:
        assert i != j and not adjacency[i, j]
        adjacency[i, j] = adjacency[j, i] = 1
    rows, q, x, degree = gain(adjacency, g, depth)
    probabilities = rows**2/q[:, None]
    active = np.minimum(q, 1.)
    disagreements = []
    energy = 0.
    for i, j in edges:
        a, b = probabilities[i], probabilities[j]
        u, v = active[i], active[j]
        d = exact_disagreement(a, b, u, v)
        bound = abs(u-v) + min(u, v)*abs(a-b).sum()
        distance = np.linalg.norm(rows[i]-rows[j])
        assert d <= bound + TOL and bound <= 6*distance + TOL
        disagreements.append(d)
        energy += distance**2
    energy /= n
    assert energy <= 2*degree*(1/(2*depth+1)+g/4)+TOL
    assert sum(disagreements)/n <= 6*np.sqrt(degree*energy/2)+TOL

    # Column n codes recall, distinct from a self-owned fresh symbol.
    counts = np.zeros((n, n+1), dtype=np.int64)
    unequal = np.zeros(len(edges), dtype=np.int64)
    inv = np.full_like(probabilities, np.inf)
    np.divide(1., probabilities, out=inv, where=probabilities > 0)
    for _ in range(TRIALS//BATCH):
        clocks = rng.exponential(size=(BATCH, n))
        assert np.all(clocks > 0)
        times = clocks[:, None, :]*inv[None, :, :]
        owner = np.argmin(times, axis=2)
        winner_time = np.min(times, axis=2)
        owner[-np.expm1(-winner_time) > active] = n
        for i in range(n):
            counts[i] += np.bincount(owner[:, i], minlength=n+1)
        for k, (i, j) in enumerate(edges):
            unequal[k] += np.count_nonzero(owner[:, i] != owner[:, j])
        # Every non-self link strictly decreases a single priority.
        # This rules out directed ownership cycles of length at least two.
        priority = clocks / np.diag(rows)
        batches, sites = np.nonzero((owner < n) & (owner != np.arange(n)))
        assert np.all(priority[batches, owner[batches, sites]] < priority[batches, sites])
    target = np.column_stack((rows**2, x))
    assert np.max(abs(counts/TRIALS-target)) < SAMPLE_TOL
    assert np.all(abs(unequal/TRIALS-disagreements) < SAMPLE_TOL)
    mean = f'{np.mean(disagreements):.5f}' if edges else 'n/a'
    print(f'{name:14s} {n:2d} {len(edges):3d} {x.mean():.5f} {mean:>12s}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    assert TRIALS % BATCH == 0
    rng = np.random.default_rng(20261229)
    print('Graph           n   m  recall  edge change')
    for problem in examples():
        check(problem, rng)
    print('Recall is the mean gain. Edge change is the integrated probability')
    print('of different owners, with recall treated as a single extra outcome.')
    print(f'{TRIALS} coupled trials per graph. All marginal and edge frequencies')
    print(f'agreed with predictions to absolute tolerance {SAMPLE_TOL}.')
    print('Box optimality, full gain identity, symmetric kernel, disagreement')
    print('bounds and strict descent along every sampled non-self link passed.')
