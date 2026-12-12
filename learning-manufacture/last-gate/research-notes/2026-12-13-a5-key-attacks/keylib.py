"""The A5 labelling key: group models, hosts, key generation.

Key.  Public: a host H (m = 4n/3 ordered triples on n vertices, every vertex in four triples)
and y = F_H(z), y_j = z_a z_b z_c.  Secret: the labelling z in G^n.

Two models of the same group of order 60 are used by the attacks:
  - SL2(F4), 2x2 matrices of determinant 1 over F4 (algebraic attack);
  - its action on the five points of the projective line over F4, which is A5 (coset attack).
The twin control is SL2(F2), isomorphic to S3, acting on the three points of P^1(F2).
"""
import itertools, random

# ---------- F4 = {0, 1, a, a^2 = a + 1}, coded 0, 1, 2, 3; addition is XOR ----------
F4_MUL = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
F4_INV = [None, 1, 3, 2]


def f_mul(q):
    """multiplication of F_q for q in {2, 4} (elements coded 0..q-1, addition XOR)"""
    if q == 4:
        return lambda x, y: F4_MUL[x][y]
    return lambda x, y: x & y


class Group:
    """SL2(F_q), q in {2, 4}: elements are tuples (a, b, c, d) for [[a, b], [c, d]]."""

    def __init__(self, q):
        self.q = q
        mul = f_mul(q)
        self.fmul = mul
        F = range(q)
        self.elts = [e for e in itertools.product(F, repeat=4)
                     if (mul(e[0], e[3]) ^ mul(e[1], e[2])) == 1]
        self.idx = {e: i for i, e in enumerate(self.elts)}
        self.order = len(self.elts)
        self.one = self.idx[(1, 0, 0, 1)]
        self.MUL = [[self.idx[self._mm(x, y)] for y in self.elts] for x in self.elts]
        self.INV = [row.index(self.one) for row in self.MUL]
        # projective line: points (1 : t) for t in F_q, and (0 : 1)
        self.points = [(1, t) for t in F] + [(0, 1)]
        self.deg = len(self.points)
        pid = {p: i for i, p in enumerate(self.points)}
        inv = {1: 1, 2: 3, 3: 2}

        def norm(p):
            if p[0] != 0:
                s = inv[p[0]]
                return (1, mul(s, p[1]))
            return (0, 1)
        # column action: g . (x, y)^T ; perm[g][p] = image of point p; (g h)(p) = g(h(p))
        self.perm = []
        for (a, b, c, d) in self.elts:
            img = []
            for (x, y) in self.points:
                img.append(pid[norm((mul(a, x) ^ mul(b, y), mul(c, x) ^ mul(d, y)))])
            self.perm.append(tuple(img))
        assert len(set(self.perm)) == self.order   # faithful action
        self.of_perm = {p: i for i, p in enumerate(self.perm)}

    def _mm(self, x, y):
        m = self.fmul
        return (m(x[0], y[0]) ^ m(x[1], y[2]), m(x[0], y[1]) ^ m(x[1], y[3]),
                m(x[2], y[0]) ^ m(x[3], y[2]), m(x[2], y[1]) ^ m(x[3], y[3]))

    def prod3(self, a, b, c):
        return self.MUL[self.MUL[a][b]][c]


# ---------- hosts ----------
def regular(n, d, rng, simple=True):
    """random 3-uniform d-regular host, configuration model (as in gadget/a5lib.py)"""
    while True:
        pts = [v for v in range(n) for _ in range(d)]
        rng.shuffle(pts)
        E = [tuple(pts[3 * i:3 * i + 3]) for i in range(len(pts) // 3)]
        if not all(len(set(e)) == 3 for e in E):
            continue
        if simple and len(set(frozenset(e) for e in E)) < len(E):
            continue
        return E


def shared_pairs(W):
    cnt = {}
    for j, w in enumerate(W):
        for a in range(3):
            for b in range(a + 1, 3):
                cnt.setdefault(frozenset((w[a], w[b])), []).append(j)
    return [l for l in cnt.values() if len(l) > 1]


def linear_host(n, d, rng, tries=2000):
    """a d-regular host in which two triples share at most one vertex (rejection, then swaps)"""
    for _ in range(tries):
        W = [list(w) for w in regular(n, d, rng)]
        for _ in range(20000):
            bad = shared_pairs([tuple(w) for w in W])
            if not bad:
                return [tuple(w) for w in W]
            j = rng.choice(rng.choice(bad))
            k = rng.randrange(len(W))
            if k == j:
                continue
            a, b = rng.randrange(3), rng.randrange(3)
            if W[k][b] in W[j] or W[j][a] in W[k]:
                continue
            W[j][a], W[k][b] = W[k][b], W[j][a]
    raise RuntimeError('no linear host found')


def keygen(G, n, d, seed, linear=True):
    """returns (host W, secret z, public y)"""
    rng = random.Random(seed)
    W = linear_host(n, d, rng) if linear else regular(n, d, rng)
    z = [rng.randrange(G.order) for _ in range(n)]
    y = [G.prod3(z[u], z[v], z[w]) for (u, v, w) in W]
    return W, z, y


def check(G, W, y, z):
    return all(G.prod3(z[u], z[v], z[w]) == y[j] for j, (u, v, w) in enumerate(W))


if __name__ == '__main__':
    A = Group(4)
    S = Group(2)
    assert A.order == 60 and A.deg == 5 and S.order == 6 and S.deg == 3
    # A5: all permutations even
    def even(p):
        return sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j]) % 2 == 0
    assert all(even(p) for p in A.perm)
    # homomorphism check: perm[gh] = perm[g] o perm[h]
    for G in (A, S):
        for g in range(G.order):
            for h in range(G.order):
                gh = G.MUL[g][h]
                assert G.perm[gh] == tuple(G.perm[g][G.perm[h][p]] for p in range(G.deg))
    W, z, y = keygen(A, 12, 4, 1)
    assert check(A, W, y, z) and not shared_pairs(W)
    print('ok: SL2(F4) = A5 (60 even permutations of 5 points), SL2(F2) = S3; linear host n=12 built')
