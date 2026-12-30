#!/usr/bin/env python3
"""Exact finite checks for two balanced noise models. Python 3, standard library.

A bit encodes a sign, with 0 for +1. Integer weights are exact throughout.
Only logs, exponentials and the displayed decimal summaries use floating point.
All graph computations here concern one honest frame unless specified otherwise.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, exp, fsum, isclose, log, log2


def check(x, y):
    assert isclose(x, y, rel_tol=2e-11, abs_tol=2e-13), (x, y)


def h2(p):
    p = float(p)
    return 0.0 if p in (0., 1.) else -p*log2(p) - (1-p)*log2(1-p)


def channel_test(eta, paired):
    """Check balance, uniform marginals and kappa directly from the rows."""
    size = 4 if paired else 2
    rows = {}
    for x, z in product(range(size), repeat=2):
        a = (x ^ z) & 1
        b = (x & 1) ^ (x >> 1) ^ (z >> 1)
        word = (a | b << 1) if paired else a
        rows[x, z] = {word: (1+eta)/2, word ^ (size//2): (1-eta)/2}
    for x, y in product(range(size), repeat=2):
        assert sum(rows[x, z].get(y, 0) for z in range(size)) == 1
        assert sum(rows[z, x].get(y, 0) for z in range(size)) == 1
    kappa = sum(t*t for row in rows.values() for t in row.values()) / size
    assert kappa == (2 if paired else 1) * (1+eta*eta)
    return kappa


def latent_counts(n, edges, paired):
    """Count noiseless histories by first g bit and the two frame words."""
    out = Counter()
    for x in product(range(4 if paired else 2), repeat=n):
        a = b = 0
        for k, (i, j) in enumerate(edges):
            if paired:
                a |= ((x[i] ^ x[j]) & 1) << k
                b |= ((x[i] & 1) ^ (x[i] >> 1) ^ (x[j] >> 1)) << k
            else:
                b |= (x[i] ^ x[j]) << k
        out[x[0] & 1, a, b] += 1
    return out


def noisy_law(counts, m, eta):
    """Convolve the B word with independent sign errors of mean eta."""
    p = (1-eta)/2
    u, d = p.numerator, p.denominator
    weights = [u**j * (d-u)**(m-j) for j in range(m+1)]
    law = Counter()
    for flip in range(1 << m):
        w = weights[bin(flip).count('1')]
        if w:
            for (g, a, b), multiplicity in counts.items():
                law[g, a, b ^ flip] += w*multiplicity
    den = sum(counts.values()) * d**m
    assert sum(law.values()) == den
    return law, den


def observable_frame(law):
    out = Counter()
    for (_, a, b), w in law.items():
        out[a, b] += w
    return out


def triangle_test(eta):
    # For 0 -> 1 -> 2, 0 -> 2, the B parity estimates g_1.
    # Multiply by A_01 to estimate g_0. A reoriented B is B*A.
    edges = list(combinations(range(3), 2))
    base = latent_counts(3, edges, True)
    for mask in range(8):
        directed = [(j, i) if mask >> k & 1 else (i, j)
                    for k, (i, j) in enumerate(edges)]
        counts = latent_counts(3, directed, True)
        assert Counter({(g, a, b ^ (mask & a)): w
                        for (g, a, b), w in counts.items()}) == base
        law, den = noisy_law(counts, 3, eta)
        correct = 0
        for (g, a, b), w in law.items():
            hint = (bin(b ^ (mask & a)).count('1') ^ a) & 1
            sign = 1 if hint == g else -1
            assert F(w, den) == (1 + sign * eta**3)/64
            if hint == g:
                correct += w
        assert F(correct, den) == (1 + eta**3)/2


def four_test(eta):
    edges = list(combinations(range(4), 2))
    counts = latent_counts(4, edges, True)
    law, den = noisy_law(counts, 6, eta)
    baseline = observable_frame(law)
    for mask in range(64):
        directed = [(j, i) if mask >> k & 1 else (i, j)
                    for k, (i, j) in enumerate(edges)]
        other = latent_counts(4, directed, True)
        assert Counter({(g, a, b ^ (mask & a)): w
                        for (g, a, b), w in other.items()}) == counts
    # Compare every observable word, including its support and its level.
    # Conditional on the A word, the only nontrivial Fourier terms
    # correspond to the three unoriented 4-cycles of K4.
    cycles = (0b011110, 0b101101, 0b110011)
    assert all(all(sum((mask >> k) & 1 for k, edge in enumerate(edges)
                       if i in edge) == 2 for i in range(4)) for mask in cycles)
    expected = Counter()
    for labels in product(range(2), repeat=3):
        g = (0,) + labels
        a = sum((g[i] ^ g[j]) << k for k, (i, j) in enumerate(edges))
        shift = sum(g[i] << k for k, (i, _) in enumerate(edges))
        for b in range(64):
            s = sum((-1)**bin((b ^ shift) & mask).count('1') for mask in cycles)
            expected[a, b] = (1 + s*eta**4)/512
    assert {key: F(w, den) for key, w in baseline.items()} == expected
    assert Counter(expected.values()) == Counter({
        (1+3*eta**4)/512: 128, (1-eta**4)/512: 384})
    tc = 12 + fsum((w/den)*log2(w/den) for w in baseline.values())
    x = float(eta)**4
    check(tc, 3 + (1+3*x)*log2(1+3*x)/4 + 3*(1-x)*log2(1-x)/4)
    delta = 3*log2(channel_test(eta, True)) - tc
    assert delta >= 0
    return tc, delta, delta/float(eta)**2


def chain_test(eta, m):
    """M disjoint triangles joined by M-1 bridges; fresh independent masks.

    With no adversarial change (delta < 1/(3M)), transport every hint
    to one root using the exact first-coordinate edge differences.
    Evaluate the majority decoder and the Bayes decoder of these hints.
    """
    assert m % 2 == 1
    p = (1-eta**3)/2
    u, d = p.numerator, p.denominator
    den = d**m
    weights = [comb(m, k) * u**k * (d-u)**(m-k) for k in range(m+1)]
    assert sum(weights) == den
    error = F(sum(weights[m//2+1:]), den)
    bound = min(0.5, exp(-m * float(eta)**6 / 2))
    majority = 1 - h2(error)
    bayes = 1 - fsum((w/den)*h2(F(w, w+weights[m-k]))
                     for k, w in enumerate(weights))
    assert float(error) <= bound + 1e-14
    assert 1-h2(bound) <= majority+1e-13 <= bayes+2e-13 <= 1+3e-13
    return float(error), 1-h2(bound), majority, bayes


def subdivision_test(m, p, enumerate_bonds):
    """M edges per original edge; test the elementary erasure coupling."""
    q = 1-2*p
    # Counts of simple paths in a cubic graph bound reachable base sites.
    assert 2*q**m < 1
    s = 1 + 3*q**m/(1-2*q**m)
    bound = (m-1)+2*(1+3*(m-1))*s
    if not enumerate_bonds:
        return None, bound
    edges = []
    n = 4
    for i, j in combinations(range(4), 2):
        path = [i] + list(range(n, n+m-1)) + [j]
        n += m-1
        edges.extend(zip(path, path[1:]))
    assert len(edges) == 6*m
    u, d = q.numerator, q.denominator
    weights = [u**j * (d-u)**(6*m-j) for j in range(6*m+1)]
    sums = [0]*n
    for mask in range(1 << (6*m)):
        parent, size = list(range(n)), [1]*n
        for k, (i, j) in enumerate(edges):
            if mask >> k & 1:
                while i != parent[i]:
                    i = parent[i]
                while j != parent[j]:
                    j = parent[j]
                if i != j:
                    parent[i] = j
                    size[j] += size[i]
        w = weights[bin(mask).count('1')]
        for v in range(n):
            i = v
            while i != parent[i]:
                i = parent[i]
            sums[v] += w*size[i]
    actual = F(max(sums), d**(6*m))
    assert 1 <= actual <= n and actual <= bound
    return actual, bound


def bsc_test(p):
    q = 1-2*p
    kappa = channel_test(q, False)
    counts = latent_counts(4, list(combinations(range(4), 2)), False)
    law, den = noisy_law(counts, 6, q)
    frame = observable_frame(law)
    tc = 6 + fsum((w/den)*log2(w/den) for w in frame.values())
    gap = 3*log2(kappa) - tc
    assert 0 < gap <= 6*h2(p)
    ideal = observable_frame(counts)
    tv = sum(abs(F(w, den)-F(ideal[key], 16)) for key, w in frame.items())/2
    assert tv <= 1-(1-p)**6 <= 6*p
    assert 1-(1-p)**18 <= 18*p
    return gap, float(tv)


def main():
    etas = [F(1, 2**k) for k in (1, 2, 3, 5, 8, 10)]
    print("Paired signs. Exact row, triangle and K4 word probabilities.")
    print("eta          TC(K4)          deficit         deficit/eta^2")
    for eta in etas:
        triangle_test(eta)
        tc, gap, ratio = four_test(eta)
        print(f"{str(eta):9} {tc:15.11f}  {gap:14.8g}  {ratio:14.9f}")
    assert abs(ratio - 3/log(2)) < 3e-6
    print(f"Predicted limiting ratio {3/log(2):.9f}")
    print(f"{8*len(etas)} triangle orientations and {64*len(etas)} K4 orientations checked across parameters.")
    print("Triangle chains. Gains in bits per vertex, ignoring all pins.")
    print("eta       M     majority error     Hoeffding floor    majority gain     Bayes hint gain")
    chains = [(F(1,2), 1), (F(1,2), 31), (F(1,2), 511),
              (F(1,2), 1023), (F(3,4), 63), (F(1,4), 4095)]
    for eta, m in chains:
        values = chain_test(eta, m)
        print(f"{str(eta):5} {m:6}  " + "  ".join(f"{x:16.10g}" for x in values))
    print("Binary symmetric channel. One-frame TV and cubic subdivision bounds.")
    print("p          M    K4 deficit     TV(K4)     max E|C| on K4 lift    cubic upper bound")
    masks = 0
    for p, m in [(F(2,5), 1), (F(1,4), 2), (F(1,8), 3),
                 (F(1,100), 35), (F(1,1000), 347)]:
        gap, tv = bsc_test(p)
        actual, bound = subdivision_test(m, p, m <= 3)
        if actual is not None:
            masks += 1 << (6*m)
        value = f"{float(actual):.8f}" if actual is not None else "not enumerated"
        print(f"{str(p):8} {m:3} {gap:13.8g} {tv:11.8g} {value:>22} {float(bound):19.8g}")
    print(f"{len(chains)} chain cases, 5 BSC cases and {masks:,} independent bond masks checked.")
    print("All checks passed. These finite checks do not prove the limiting laws.")


if __name__ == "__main__":
    main()
