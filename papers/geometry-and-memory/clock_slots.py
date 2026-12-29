"""Scrambled edge-time cells. Exact laws with independently permuted alphabets."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import prod
from random import Random

# Four equiprobable hidden states. Each channel below gives eight times
# the conditional probabilities, allowing integer summation in the simulator.
S = range(4)
RATES = (F(1, 2), F(2, 3), F(3, 5), F(3, 4), F(1, 2), F(2, 3))
EDGES = ((0, 1), (1, 2), (0, 2), (1, 3), (4, 5))
OUT = (1, -1, 0, 0)
IN = (0, 0, 1, -1)


def channels():
    def mixed(x, z):
        return tuple(2*(y//2 == (x ^ z)//2)*(1+2*(y % 2 == (x ^ z) % 2))
                     for y in S)

    def repeated(x, z):
        s = (-1)**(x//2 + z % 2)
        return 2+s, 2+s, 4-2*s

    def exceptional(x, z):
        s = OUT[x]*IN[z]
        return 4+4*s, 4-4*s

    return mixed, repeated, exceptional


@lru_cache(None)
def kernel(rho, lag):
    # Numerator matrix and common denominator for retention plus redraw.
    x = rho**lag
    a, b = x.numerator, x.denominator
    return [[b-a+4*a*(i == j) for j in S] for i in S], 4*b


def simulator(channel, oriented, length, rng):
    letters = range(len(channel(0, 0)))
    mu = tuple(sum(channel(0, j)[y] for j in S)//4 for y in letters)
    assert sum(mu) == 8
    for i, y in product(S, letters):
        assert sum(channel(i, j)[y] for j in S) == 4*mu[y]
        assert sum(channel(j, i)[y] for j in S) == 4*mu[y]
    cells = list(product(range(len(oriented)), range(length)))
    rng.shuffle(cells)
    slots = range(len(cells))
    rename = [rng.sample(letters, len(letters)) for _ in slots]
    marg = [tuple(mu[y] for y in r) for r in rename]
    f = {(i, j): tuple(a-b for a, b in zip(channel(i, j), mu))
         for i, j in product(S, repeat=2)}

    def cov(u, v):
        # Distinct edges are independent by leaf averaging. Directly sum
        # the two hidden site transitions for the same-edge covariance.
        e, s = cells[u]
        h, t = cells[v]
        if e != h:
            return [[0 for _ in letters] for _ in letters]
        c = law(e, abs(t-s))
        return [[c[i][j] for j in rename[v]] for i in rename[u]]

    @lru_cache(None)
    def law(e, lag):
        i, j = oriented[e]
        p, a = kernel(RATES[i], lag)
        q, b = kernel(RATES[j], lag)
        return [[F(sum(p[x][r]*q[z][s]*f[x, z][u]*f[r, s][v]
                       for x, z, r, s in product(S, repeat=4)), 16*a*b*64)
                 for v in letters] for u in letters]

    def aligned(u, v, p):
        # Ties are allowed only for observationally identical letters.
        r = rename[u]
        s = [rename[v][i] for i in p]
        assert all(w[x] == w[y] for x, y in zip(r, s) for w in f.values())

    def moment(interval, other):
        # Every aligned contrast is now identical in conditional mean
        # to its original naming. Integrate the two leaves, then enumerate
        # the common site's entire trajectory at the required times.
        def read(pair):
            (e, s), (h, t) = sorted(cells[v] for v in pair)
            assert e == h and s < t
            return oriented[e], s, t
        e, s, t = read(interval)
        h, u, v = read(other)
        shared = set(e) & set(h)
        if not shared:
            def expected(pair):
                (i, start), (_, end) = [cells[c] for c in pair]
                m = law(i, abs(end-start))
                return sum(m[y][y] for y in letters)
            return expected(interval)*expected(other)
        centre, = shared
        def leaf(edge, lag):
            i, j = edge
            p, a = kernel(RATES[j if i == centre else i], lag)
            def row(x, z):
                return f[x, z] if i == centre else f[z, x]
            return [[sum(p[z][r]*sum(b*c for b, c in zip(row(x, z), row(y, r)))
                         for z, r in product(S, repeat=2)) for y in S] for x in S], 4*a*64
        a, da = leaf(e, t-s)
        b, db = leaf(h, v-u)
        times = sorted({s, t, u, v})
        jumps = [(i, j, *kernel(RATES[centre], j-i))
                 for i, j in zip(times, times[1:])]
        total = 0
        for path in product(S, repeat=len(times)):
            z = dict(zip(times, path))
            total += a[z[s]][z[t]]*b[z[u]][z[v]]*prod(
                p[z[i]][z[j]] for i, j, p, _ in jumps)
        return F(total, 4*da*db*prod(d for _, _, _, d in jumps))

    return cells, marg, cov, aligned, moment


def read_slots(marg, cov, aligned, moment):
    ids = set(range(len(marg)))
    tracks = []
    while ids:
        root = min(ids)
        def norm(i, j):
            return sum(x*x for row in cov(i, j) for x in row)
        group = [root]+[i for i in ids if i != root and norm(root, i)]
        ids.difference_update(group)
        end = min(combinations(group, 2), key=lambda p: norm(*p))[0]
        track = [end]+sorted((v for v in group if v != end),
                             key=lambda i: -norm(end, i))
        letters = range(len(marg[end]))
        traces = []
        for v in track[1:]:
            matrix = cov(end, v)
            val, p = max((sum(matrix[i][p[i]] for i in letters), p)
                         for p in permutations(letters)
                         if all(marg[end][i] == marg[v][p[i]] for i in letters))
            aligned(end, v, p)
            traces.append(val)
        tracks.append((track, traces[1]/traces[0]))
    links = {}
    for (a, x), (b, y) in combinations(tracks, 2):
        def probe(k, opposite):
            j = len(b)-1 if opposite else 0
            return moment((a[0], a[k]), (b[j], b[abs(j-k)]))/(x*y)**k
        k = len(a)-2
        fwd, rev = probe(k, False), probe(k, True)
        if fwd != rev:
            links[a[0], b[0]] = fwd > rev
        elif not fwd:
            same, opposite = probe(1, False), probe(1, True)
            assert (same == 0) != (opposite == 0)
            links[a[0], b[0]] = same == 0
    return tracks, links


def sharpness(length):
    # Exact sign moments of a two-edge directed path with disjoint activity.
    # Given the states, a chosen sign contributes OUT[source] * IN[target].
    # Each site's contribution can be summed by a separate forward recursion.
    masks = tuple(product((0, 1), repeat=length))
    @lru_cache(None)
    def site(i, left, right):
        k, d = kernel(RATES[i], 1)
        p = [1]*4
        for t, (a, b) in enumerate(zip(left, right)):
            if t:
                p = [sum(p[z]*k[z][x] for z in S) for x in S]
            p = [p[x]*IN[x]**a*OUT[x]**b for x in S]
        return F(sum(p), 4*d**(length-1))
    zeros = (0,)*length
    def joint(a, b):
        return site(0, zeros, a)*site(1, a, b)*site(2, b, zeros)
    count = sum(joint(a, b) != joint(a, b[::-1]) for a, b in product(masks, repeat=2))
    print(f"{length} frames: {count} of {4**length} sign moments change on one reversal.")
    assert (count == 0) == (length == 3)


if __name__ == "__main__":
    rng = Random(2471)
    runs = comparisons = 0
    for channel, length, orientations in product(channels(), (4, 5),
                                                  product((-1, 1), repeat=4)):
        edges = [e[::d] for e, d in zip(EDGES, orientations+(1,))]
        cells, *inputs = simulator(channel, edges, length, rng)
        tracks, links = read_slots(*inputs)
        assert len(tracks) == len(edges)
        for t, a in tracks:
            i = cells[t[0]][0]
            assert {cells[v][0] for v in t} == {i}
            assert [cells[v][1] for v in t] in [list(range(length)), list(reversed(range(length)))]
            assert a == prod(RATES[v] for v in edges[i])
        for (t, _), (u, _) in combinations(tracks, 2):
            i, s = cells[t[0]]
            j, z = cells[u[0]]
            expected = (s == z) if set(edges[i]) & set(edges[j]) else None
            assert links.get((t[0], u[0])) == expected
            comparisons += 1
        runs += 1
    print(f"{runs} scrambled layouts, {comparisons} track comparisons.")
    print("All tracks, conditional letter contrasts, edge rates and relative orders recovered.")
    sharpness(3)
    sharpness(4)
