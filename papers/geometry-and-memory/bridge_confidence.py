"""Conservative inference from independent repetitions of three scrambled frames.

Python 3.10+, standard library. The channel must be balanced, shared, nonconstant
and stationary. The probe is simple and connected. Each slot has a persistent
coding. All L possible letters, including those absent in this sample, must
be declared. For the deficit, provide the cycle rank of the actual probe.
Confidence bounds are statistical, not interval-arithmetic certificates.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, log, log2, sqrt
from random import Random
import argparse
import csv
import json


def matching_max(weights):
    """Maximum-weight perfect matching on a small L by L bipartite graph."""
    best = {0: 0.0}
    for row in weights:
        nxt = {}
        for used, score in best.items():
            for j, w in enumerate(row):
                if not used & (1 << j):
                    mask = used | (1 << j)
                    nxt[mask] = max(score + w, nxt.get(mask, -1.0))
        best = nxt
    return best[(1 << len(weights)) - 1]


def entropy(c):
    n = sum(c.values())
    return sum((v/n) * log2(n/v) for v in c.values() if v)


def binary_entropy(p):
    return -p * log2(p) - (1-p)*log2(1-p) if 0 < p < 1 else 0.0


def infer(rows, L, b=None, alpha=0.05, tv_bias=0.0):
    """Use a fixed training half for the tracks, the other for entropy."""
    if len(rows) < 2 or not (0 < alpha < 1) or not (0 <= tv_bias <= 1):
        raise ValueError("Check repetitions, alpha and systematic TV bound")
    slots = len(rows[0])
    m = slots // 3
    if slots != 3*m or m < 1 or L < 2 or (b is not None and not 0 <= b < m):
        raise ValueError("Invalid slot count, alphabet or rank")
    if any(len(row) != slots or any(not 0 <= x < L for x in row) for row in rows):
        raise ValueError("All rows must have the same size, with letters 0 to L-1")
    n = len(rows)//2
    train, test = rows[:n], rows[n:]
    cols = list(zip(*train))
    mu = [Counter(c) for c in cols]
    cells = slots*L + comb(slots, 2)*L*L
    eps = sqrt(log(4*cells/alpha)/(2*n)) + tv_bias
    bounds = {}
    links = [set() for _ in cols]
    for i, j in combinations(range(slots), 2):
        pairs = Counter(zip(cols[i], cols[j]))
        lo, hi = [], []
        for u in range(L):
            lo.append([])
            hi.append([])
            for v in range(L):
                p = pairs[u, v]/n
                d = (mu[i][u] + mu[j][v])/n
                lo[-1].append(2*max(0, p-eps)/(d+2*eps))
                hi[-1].append(min(1., 2*(p+eps)/(d-2*eps)) if d > 2*eps else 1.)
        lower, upper = matching_max(lo)-1, matching_max(hi)-1
        bounds[i, j] = bounds[j, i] = max(0., lower), max(0., upper)
        if lower > 0:
            links[i].add(j)
            links[j].add(i)
    result = dict(N=len(rows), slots=slots, confidence=1-alpha, training_cell_radius=eps,
                  kappa_interval=[1., float(L)], middle_slots=None, deficit_interval=None)
    def conflict():
        return dict(N=len(rows), status="Inconsistent confidence bounds. Check assumptions or collect more repetitions.")
    if any(len(neighbors)>2 for neighbors in links):
        return conflict()
    triples = {tuple(sorted([i, *nbrs])) for i,nbrs in enumerate(links) if len(nbrs)==2}
    if len(set(v for tr in triples for v in tr)) < 3*len(triples):
        return conflict()
    lower, upper = 1., float(L)
    middles = []
    for tr in sorted(triples):
        maxima = []
        for j in tr:
            i, k = [v for v in tr if v != j]
            x, y, z = bounds[i,j], bounds[j,k], bounds[i,k]
            if z[1] > 0:
                lower = max(lower, 1+x[0]*y[0]/z[1])
            maxima.append(1+x[1]*y[1]/z[0] if z[0] > 0 else float(L))
            if z[1] < min(x[0], y[0]):
                middles.append(j)
        upper = min(upper, max(maxima))
    if lower > upper + 1e-10:
        return conflict()
    result["kappa_interval"] = [lower, upper]
    if len(middles) != m:
        result["status"] = "At least one time middle is unresolved. Abstain on the deficit."
        return result
    result["middle_slots"] = sorted(middles)
    if b is None:
        result["status"] = "Provide a known cycle rank to bound the deficit."
        return result
    counts = Counter(tuple(row[j] for j in middles) for row in test)
    tc = sum(entropy(Counter(row[j] for row in test)) for j in middles) - entropy(counts)
    # E[TV] <= sqrt(L**m / n_test)/2. Bounded differences for TV.
    tail = sqrt(log(2/alpha)/(2*len(test)))
    size_term = 1.0 if L**m >= 4*len(test) else sqrt(L**m/len(test))/2
    v = min(1., size_term+tail+tv_bias)
    # Entropy difference <= h2(min(v,1/2)) + v log2(d) by coupling.
    width = (m+1)*binary_entropy(min(v,0.5)) + 2*m*v*log2(L)
    result["holdout_total_correlation"] = tc
    result["holdout_tv_radius"] = v
    result["deficit_interval"] = [max(0., b*log2(lower)-tc-width),
                                  min(b*log2(upper), b*log2(upper)-tc+width)]
    if result["deficit_interval"][0] > result["deficit_interval"][1] + 1e-10:
        return conflict()
    result["status"] = ("Positive deficit detected." if result["deficit_interval"][0]>0
                        else "Compatible at this resolution. Exact equality is not established.")
    return result


def exact_k4_deficit(flip_numerator):
    """Integer histogram of report words for flip probability j/10."""
    counts = Counter()
    for x in product(range(2), repeat=4):
        clean = tuple(a ^ b for a,b in combinations(x, 2))
        for err in product(range(2), repeat=6):
            word = tuple(a ^ b for a,b in zip(clean,err))
            w = sum(err)
            counts[word] += flip_numerator**w * (10-flip_numerator)**(6-w)
    assert sum(counts.values()) == 16*10**6
    kappa = 1+(1-2*flip_numerator/10)**2
    return 3*log2(kappa) - (6-entropy(counts))


def demo(n=310000):
    """Binary K4, fixed shuffling and letter flips. Independent restarts."""
    rng = Random(165)
    order = list(range(18))
    rng.shuffle(order)
    flip = [rng.randrange(2) for _ in order]
    truth = sorted(i for i, j in enumerate(order) if 6 <= j < 12)
    for noise in (0., 0.1):
        rows = []
        for _ in range(n):
            x = [rng.randrange(2) for _ in range(4)]
            raw = []
            for t in range(3):
                if t:
                    x = [a if rng.random() < rho else rng.randrange(2)
                         for a, rho in zip(x, (.84, .86, .88, .9))]
                raw.extend(a ^ c ^ int(rng.random() < noise) for a,c in combinations(x, 2))
            rows.append(tuple(raw[j]^f for f,j in zip(flip,order)))
        out = infer(rows, 2, 3)
        kappa = 1+(1-2*noise)**2
        assert out["kappa_interval"][0] <= kappa <= out["kappa_interval"][1]
        assert out["middle_slots"] == truth
        delta = exact_k4_deficit(round(noise*10))
        low, high = out["deficit_interval"]
        assert low <= delta <= high
        assert (low > 0) == bool(noise)
        print(json.dumps(dict(noise=noise, true_kappa=kappa, true_deficit=round(delta,10),
                              true_middles=truth, **out), indent=2))
    assert infer([[0]*18, [1]*18],2,3)["middle_slots"] is None


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--csv", help="No header. One row per independent movie, integer letters.")
    p.add_argument("--letters", type=int)
    p.add_argument("--rank", type=int)
    p.add_argument("--alpha", type=float, default=.05)
    p.add_argument("--tv-bias", type=float, default=0.)
    args = p.parse_args()
    if args.csv:
        if args.letters is None:
            p.error("--letters is required with --csv")
        with open(args.csv, newline="", encoding="utf-8") as f:
            data = [list(map(int, row)) for row in csv.reader(f)]
        print(json.dumps(infer(data, args.letters, args.rank, args.alpha, args.tv_bias), indent=2))
    else:
        if (args.rank is not None or args.letters is not None or
                args.alpha != .05 or args.tv_bias != 0.):
            p.error("Data options require --csv. Run without options for the fixed demo.")
        demo()
