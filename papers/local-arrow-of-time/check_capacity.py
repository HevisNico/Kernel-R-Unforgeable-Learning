"""Independent finite tests for capacity.tex. Python 3.10+, standard library."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import fsum, inf, log, log2, prod, sqrt


def subsets(mask):
    original = mask
    while mask:
        yield mask
        mask = (mask - 1) & original


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def pack(adj, selected):
    """Tree packing in Lemma 4, with distances checked in the selected region."""
    seen, groups = set(), []
    n = len(adj)
    distance = [[0 if i == j else inf for j in range(n)] for i in range(n)]
    for v in vertices(selected):
        for w in vertices(adj[v] & selected):
            distance[v][w] = 1
    for v in vertices(selected):
        for i, j in product(vertices(selected), repeat=2):
            distance[i][j] = min(distance[i][j], distance[i][v]+distance[v][j])

    def visit(v):
        seen.add(v)
        available = [v]
        for w in vertices(adj[v] & selected):
            if w not in seen:
                available.extend(visit(w))
        r = len(available) % 3
        if r == 2:
            assert distance[v][available[1]] == 1
        for i in range(r, len(available), 3):
            triple = available[i:i+3]
            assert all(distance[x][y] <= 4 for x, y in combinations(triple, 2))
            groups.extend(triple)
        return available[:r]

    lost, roots = 0, 0
    for v in vertices(selected):
        if v not in seen:
            lost += len(visit(v))
            roots += 1
    assert len(set(groups)) == len(groups)
    assert len(groups) + lost == selected.bit_count()
    assert lost <= 2*roots
    return len(groups)


def graph_check():
    count, tests = 0, 0
    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        full = (1 << n)-1
        for flags in range(1 << len(edges)):
            adj = [0]*n
            for i in vertices(flags):
                v, w = edges[i]
                adj[v] |= 1 << w
                adj[w] |= 1 << v
            count += 1
            cuts = {s: {t: sum((adj[v] & (s ^ t)).bit_count() for v in vertices(t))
                        for t in subsets(s)} for s in range(full+1)}

            @lru_cache(None)
            def optimal(s, k):
                if s.bit_count() <= k:
                    return 0
                return min(cuts[s][t]+optimal(s ^ t, k)
                           for t in subsets(s) if t.bit_count() <= k and t & (s & -s))

            for k, twice_a in product(range(1, n+1), (1, 2, 3)):
                # Exact maximizing size in (4), checked independently of removal.
                size, witness = max((s.bit_count(), s) for s in cuts if all(
                    2*c >= twice_a*t.bit_count() for t, c in cuts[s].items()
                    if t.bit_count() <= k))
                cost, rem = 0, full
                while True:
                    small = [t for t, c in cuts[rem].items()
                             if t.bit_count() <= k and 2*c < twice_a*t.bit_count()]
                    if not small:
                        break
                    t = min(small)
                    cost += cuts[rem][t]
                    rem ^= t
                assert rem.bit_count() <= size
                assert 2*cost <= twice_a*(n-rem.bit_count())
                # Summing the boundaries of pieces intersected with the witness.
                assert twice_a*size <= 4*optimal(full, k)
                inside = sum((adj[v] & rem).bit_count() for v in vertices(rem))//2
                assert optimal(full, k) <= cost+inside
                active = pack(adj, witness)
                assert active*(k+1) >= size*(k-1)
                tests += 1
    print(f"Geometry, {count} labeled graphs, {tests} expansion, cut and packing cases")


def entropy(q, alpha=1):
    if alpha == inf:
        return -log2(max(q))
    if alpha == 1:
        return -fsum(v*log2(v) for v in q)
    return log2(fsum(v**alpha for v in q))/(1-alpha)


def divergence(p, q, alpha):
    if alpha == inf:
        return log2(max(x/y for x, y in zip(p, q)))
    if alpha == 1:
        return fsum(x*log2(x/y) for x, y in zip(p, q))
    return log2(fsum(x**alpha*y**(1-alpha) for x, y in zip(p, q)))/(alpha-1)


def subspaces(m):
    # All binary linear spaces, independently of a choice of generator matrix.
    spaces = {frozenset({0})}
    layer = spaces.copy()
    for _ in range(m):
        layer = {space.union(x ^ v for x in space) for space in layer
                 for v in range(1 << m) if v not in space}
        spaces.update(layer)
    return spaces


def noise_check():
    cases, translations = 0, 0
    for m in range(1, 5):
        n = 1 << m
        values = range(n)
        uniform = [1/n]*n
        trial = [(i+1)*2/(n*(n+1)) for i in values]
        for w in subspaces(m):
            dim = len(w).bit_length()-1
            dual = {v for v in values if all((v & x).bit_count() % 2 == 0 for x in w)}
            assert len(dual)*len(w) == n
            distance = min((z.bit_count() for z in dual if z), default=m+1)
            for mask in values:
                multiplicity = Counter(x & mask for x in w)
                fair = len(multiplicity) == 1 << mask.bit_count() and len(set(multiplicity.values())) == 1
                assert fair == (not any(z and (z & mask) == z for z in dual))
                if mask.bit_count() < distance:
                    assert fair
            mean_dist = sum(min((x ^ z).bit_count() for z in w) for x in values)/n
            assert mean_dist >= m/2-sqrt(m*dim*log(2)/2)-1e-12
            for p in (.03, .10, .25, .48):
                flips = [p**x.bit_count()*(1-p)**(m-x.bit_count()) for x in values]
                q = [fsum(flips[x ^ z] for z in w)/len(w) for x in values]
                ell = log2((1-p)/p)
                gamma = (.5-p)*ell
                sigma = (divergence(q, uniform, 1)+divergence(uniform, q, 1))/m
                assert sigma <= gamma+1e-11
                assert sigma >= gamma-dim/m-ell*sqrt(dim*log(2)/(2*m))-1e-11
                for alpha in (.5, 1, 2, 4, inf):
                    noise = m*entropy([p, 1-p], alpha)
                    h = entropy(q, alpha)
                    assert noise-1e-11 <= h <= noise+dim+1e-11
                    shifted = [[q[x ^ z] for x in values] for z in values]
                    assert max(divergence(s, trial, alpha) for s in shifted) >= m-h-1e-11
                    assert abs(divergence(q, uniform, alpha)-(m-h)) < 1e-11
                    translations += n
                cases += 1
    print(f"Noise, {cases} subspace-rate pairs, {translations} translated Renyi comparisons")


def cycle_check():
    """Enumerate all pairs of nine-site frames and reverse their labels."""
    p = .1
    # Uniform even parity on three bits, followed by independent rate 1/10 flips.
    even = (0, 3, 5, 6)
    q = [sum(9**(3-(x ^ z).bit_count()) for z in even)//4 for x in range(8)]
    assert sum(q) == 1000 and set(q) == {189, 61}
    word = range(512)
    noise = [prod(q[(x >> i) & 7] for i in (0, 3, 6)) for x in word]
    assert sum(noise) == 10**9
    for i, j in combinations(range(9), 2):
        mask = 1 << i | 1 << j
        table = Counter()
        for x in word:
            table[x & mask] += noise[x]
        assert list(table.values()) == [10**9//4]*4

    def turn(x):
        return ((x & 63) << 3) | (x >> 6)

    hist = Counter()
    for x, y in product(word, repeat=2):
        f, b = noise[y ^ turn(x)], noise[x ^ turn(y)]
        assert b == noise[y ^ turn(turn(x))]
        hist[f, b] += 1
    den = 512*10**9
    assert sum(f*t for (f, b), t in hist.items()) == den
    risk = Fraction(sum(min(f, b)*t for (f, b), t in hist.items()), 2*den)
    sigma = fsum(t*f*log2(f/b) for (f, b), t in hist.items())/(9*den)
    law = [x/1000 for x in q]
    uniform = [1/8]*8
    target = (divergence(law, uniform, 1)+divergence(uniform, law, 1))/3
    assert abs(sigma-target) < 1e-12
    assert 0 < sigma < (.5-p)*log2((1-p)/p)
    assert 0 < risk < Fraction(1, 2)
    print(f"Cycle, 262144 pairs, sigma {sigma:.9f} bits, full Bayes risk {risk}")

    # Tensor with a tenth independent, persistent, reversible bit.
    # Single-site pair masses have denominator 20. The first nine sites
    # have pairwise independent uniform records under both updates.
    sites = [[5, 5, 5, 5]]*9 + [[9, 1, 1, 9]]
    checked = 0
    for a, b in combinations(sites, 2):
        joint = [[a[2*(x >> 1)+(y >> 1)]*b[2*(x & 1)+(y & 1)]
                  for y in range(4)] for x in range(4)]
        assert sum(map(sum, joint)) == 400
        assert joint == list(map(list, zip(*joint)))
        checked += 1
    assert (sites[-1][0]+sites[-1][3])/20 != .5
    print(f"Persistent extension, {checked} reversible pair panels, sigma {9*sigma/10:.9f} bits")


def local_symmetry_check():
    # Four-site cycle, radius one, nonuniform shared seed biases.
    # The ideal map is a permutation of the input plus correlated noise.
    # Enumerate (X,Y) and the independent predictor's bit probabilities.
    n, words = 4, range(16)

    def rotate(x):
        return ((x << 1) & 15) | (x >> 3)

    count = 0
    for bias in ((0, 0, 0, 0), (1, 2, 1, 0), (2, 2, 2, 2), (3, 4, 1, 2)):
        ideal = Counter()
        for u in words:
            ideal[u ^ rotate(u)] += prod(v if (u >> i) & 1 else 4-v
                                          for i, v in enumerate(bias))
        assert sum(ideal.values()) == 256
        for num in (1, 3, 4):
            p = num/10
            ell = log2((1-p)/p)
            flips = [num**x.bit_count()*(10-num)**(n-x.bit_count()) for x in words]
            noise = [sum(v*flips[x ^ u] for u, v in ideal.items()) for x in words]
            mass = {(x, y): noise[y ^ rotate(x)] for x, y in product(words, repeat=2)}
            den = sum(mass.values())
            assert all(sum(mass[x, y] for x in words) == den//16 for y in words)
            delta = 0
            for mask in range(1, 16):
                if mask.bit_count() > 3:
                    continue
                panel = Counter()
                for (x, y), v in mass.items():
                    panel[x & mask, y & mask] += v
                delta = max(delta, sum(abs(v-panel[b, a]) for (a, b), v in panel.items())/(2*den))
            sigma = fsum(v*log2(v/mass[y, x]) for (x, y), v in mass.items())/(den*n)
            assert sigma <= ell*(.5-p+delta)+1e-12
            for i in range(n):
                def disagree(x, y):
                    return sum(v for u, v in ideal.items() if ((rotate(x) ^ u ^ y) >> i) & 1)
                forward = sum(v*disagree(x, y) for (x, y), v in mass.items())/(den*256)
                backward = sum(v*disagree(y, x) for (x, y), v in mass.items())/(den*256)
                assert forward <= .5 and abs(backward-forward) <= delta+1e-12
                count += 1
    print(f"Independent ideal copy, {count} local mismatch comparisons")


def example_check():
    p = .1
    ell = log2((1-p)/p)
    assert (1+(.1/ell-2/200))/2 > .51
    for value in ((.5-p)*ell, 1-entropy([p, 1-p]), log2(2*(1-p)), 1.):
        print("Expander fractions 0, 1/2, 1", " ".join(f"{u*value:.4f}" for u in (0, .5, 1)))


if __name__ == "__main__":
    graph_check()
    noise_check()
    cycle_check()
    local_symmetry_check()
    example_check()
