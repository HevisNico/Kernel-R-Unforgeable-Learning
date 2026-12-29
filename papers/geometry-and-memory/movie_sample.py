"""A reproducible single-record illustration. No hidden labels enter read()."""
from collections import Counter
from itertools import combinations
from math import sqrt
import numpy as np


def simulate(n, rho, seed):
    rng = np.random.default_rng(seed)
    # A triangle, a branch and a chain, with randomly shuffled columns.
    edges = [(0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (3, 5),
             (5, 6), (6, 7), (7, 8), (8, 9), (8, 10), (10, 11)]
    rng.shuffle(edges)
    # Fair binary states. On retention use the last independently drawn bit.
    states = np.empty((n, 12), dtype=np.int8)
    for i in range(12):
        indices = np.maximum.accumulate(np.where(rng.random(n) > rho, np.arange(n), 0))
        states[:, i] = rng.integers(0, 2, n, dtype=np.int8)[indices]
    data = np.array([states[:, u] ^ states[:, v] ^ rng.integers(0, 2)
                     for u, v in edges], dtype=np.int8)
    truth = Counter(tuple(i for i, e in enumerate(edges) if v in e) for v in range(12))
    return data, truth


def read(data, tol, path_length, probe_lag):
    # Fixed illustrative tolerances. The consistency proof uses a slower
    # asymptotic threshold. The row numbers here are anonymous column names.
    m, n = data.shape
    freq = data.mean(axis=1)
    assert np.all((freq > 0) & (freq < 1))
    score = {}
    for lag in (1, 2):
        score[lag] = np.array([2*(row[:-lag]-f)*(row[lag:]-f)
                               for row, f in zip(data, freq)])
    c = [score[k].mean() for k in (1, 2)]
    rho = sqrt(c[1]/c[0])

    def query(s):
        def moment(lag):
            x = score[lag]
            y = x[s[0]]*x[s[1]]
            if len(s) == 3:
                y *= x[s[2]]
            return y.mean()
        a, b = moment(1), moment(2)
        return a > tol, rho**3*a-b > tol

    pairs = {p: query(p) for p in combinations(range(m), 2)}
    touching = {p for p, (_, fast) in pairs.items() if not fast}
    stars = []
    for s in combinations(range(m), 3):
        p = set(combinations(s, 2))
        if p <= touching and (query(s)[1] or sum(pairs[x][0] for x in p) == 1):
            stars.append(s)
    groups = set()
    for pair in touching:
        at_site = set(pair)
        for t in stars:
            if set(pair) <= set(t):
                at_site.update(t)
        groups.add(tuple(sorted(at_site)))
    sites = sorted(groups)
    for i in range(m):
        sites.extend([(i,)]*(2-sum(i in s for s in groups)))
    endpoints = [tuple(j for j, s in enumerate(sites) if i in s) for i in range(m)]
    assert all(len(e) == 2 for e in endpoints)

    paths = set()

    def extend(path, visited, u):
        if path:
            paths.add(min(path, path[::-1]))
        if len(path) == path_length:
            return
        for e in sites[u]:
            v, = (i for i in endpoints[e] if i != u)
            if v not in visited:
                extend(path+(e,), visited | {v}, v)
    for j in range(len(sites)):
        extend((), {j}, j)
    lag = probe_lag
    collisions = [np.where(row[:-lag] == row[lag:],
                            1/np.where(row[:-lag], f, 1-f), 0)-1
                  for row, f in zip(data, freq)]
    estimates = []
    for path in sorted(paths):
        v = np.ones(n-lag)
        for i in path:
            v *= collisions[i]
        estimates.append(1+v.mean()/rho**(2*lag))
    return Counter(sites), rho, len(touching), len(stars), len(paths), min(estimates)


if __name__ == "__main__":
    data, truth = simulate(300000, 0.75, 20261229)
    decoded, rate, pairs, stars, paths, count = read(data, 0.00055, 4, 3)
    print("Seeded movie with 300000 frames and 12 renamed binary columns.")
    print(f"Retention estimate {rate:.5f}; actual 0.75000.")
    print(f"{pairs} incident pairs, {stars} star triples, {paths} paths to length 4.")
    print(f"Minimum one-lag estimate {count:.5f}. Rounded count {round(count)}.")
    assert decoded == truth and abs(rate-0.75) < 0.01 and round(count) == 2
    print("Every column endpoint recovered up to the names of the sites.")
