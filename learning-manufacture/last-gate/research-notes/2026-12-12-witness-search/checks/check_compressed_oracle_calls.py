from itertools import permutations, product
from random import Random
from collections import Counter

def group(degree, even):
    ps = [p for p in permutations(range(degree)) if not even or not sum((x > y for i, x in enumerate(p) for y in p[i + 1:])) % 2]
    ix = {p: i for i, p in enumerate(ps)}
    return [[ix[tuple((p[i] for i in r))] for r in ps] for p in ps]
G = group(5, True)
C = [[(i + j) % 60 for j in range(60)] for i in range(60)]
assert len(G) == 60 and G != C and __debug__

class Algebra:

    def __init__(self, table, period):
        self.m = table
        self.e = period
        self.q = len(table)
        self.inv = [row.index(0) for row in table]
        self.powers = []
        for j in range(self.q):
            row = [0]
            for _ in range(period):
                row.append(table[row[-1]][j])
            assert row[-1] == 0
            self.powers.append(row)

    def power(self, x, r):
        return self.powers[x][r % self.e]

    def word(self, xs):
        y = 0
        for x in xs:
            y = self.m[y][x]
        return y

    def val(self, w, I):
        return self.word((w[i] for i in I))

    def transform(self, b, j, r):
        return self.word([self.power(b, r), j, self.power(b, -r - 1)])
rng = Random(56781212)

class DSU:

    def __init__(self):
        self.p = {}

    def find(self, x):
        self.p.setdefault(x, x)
        if self.p[x] != x:
            self.p[x] = self.find(self.p[x])
        return self.p[x]

    def merge(self, x, y):
        a, b = (self.find(x), self.find(y))
        if a == b:
            return False
        self.p[a] = b
        return True

# Exhaustive comparison with witnesses, then with the query inputs.
def shiftcheck(g, n, k, hosts):
    U = list(permutations(range(n), k))
    Z = list(product(range(g.q), repeat=n))
    P = {u: bytes((g.val(z, u) for z in Z)) for u in U}
    stats = Counter()
    for H, rho in hosts:
        r = max(rho) + 1
        refs = [H[rho.index(j)] for j in range(r)]
        X = [a for a in range(len(Z)) if all((P[u][a] == P[refs[j]][a] for u, j in zip(H, rho)))]
        accept = {tuple((P[u][a] for u in refs)) for a in X}

        def probes():
            expressions = set()
            for u in refs:
                for i in range(n):
                    expressions.add(bytes((g.m[Z[a][i]][P[u][a]] for a in X)))
                    expressions.add(bytes((g.m[P[u][a]][Z[a][i]] for a in X)))
            T = []
            for j in range(len(X)):
                if len({bytes((e[t] for t in T + [j])) for e in expressions}) > len({bytes((e[t] for t in T)) for e in expressions}):
                    T.append(j)
            assert len(T) < 2 * n * r
            assert len({bytes((e[t] for t in T)) for e in expressions}) == len(expressions)
            return [X[j] for j in T]
        T = probes()
        sig = {u: bytes((P[u][a] for a in T)) for u in U}
        ids = {sig[u]: j for j, u in enumerate(refs)}
        names = {u: ids[s] for u, s in sig.items() if s in ids}
        stats['profiles_only'] = stats['profiles_only'] + sum((any((P[u][a] != P[refs[j]][a] for a in X)) for u, j in names.items()))
        consistency = [(j, names[u]) for j, u in enumerate(refs) if j != names[u]]
        forest = DSU()
        path = DSU()
        edges = []
        for u, h in names.items():
            for j in range(n):
                v = u[1:] + (j,)
                if v not in names:
                    continue
                l = names[v]
                i = u[0]
                path.merge(u, v)
                if forest.merge((0, h, j), (1, i, l)):
                    edges.append((h, j, i, l))
        roots = {path.find(u): u for u in H}
        words = list(roots.values())

        def check(y, z):
            if any((y[l] != y[j] for j, l in consistency)):
                return False
            if any((g.m[y[h]][z[j]] != g.m[z[i]][y[l]] for h, j, i, l in edges)):
                return False
            return all((g.val(z, u) == y[names[u]] for u in words))
        ratio = []
        for i in range(1, n):
            v = bytes((g.m[Z[a][i]][g.inv[Z[a][0]]] for a in X))
            pair = next(((j, l) for j in range(r) for l in range(r) if all((g.m[P[refs[j]][a]][g.inv[P[refs[l]][a]]] == v[t] for t, a in enumerate(X)))), None)
            ratio.append(pair)
        if None in ratio:
            stats['missing_ratios'] += 1
            assert g.q == 2
        for y in product(range(g.q), repeat=r):
            if None in ratio:
                candidates = Z
            else:
                v = [0] + [g.m[y[j]][g.inv[y[l]]] for j, l in ratio]
                candidates = [tuple((g.m[x][b] for x in v)) for b in range(g.q)]
            ok = False
            for z in candidates:
                good = check(y, z)
                assert good == all((g.val(z, u) == y[j] for u, j in zip(H, rho)))
                ok |= good
                stats['pairs'] += 1
            assert ok == (y in accept)
            stats['inputs'] += 1
            stats['accepted'] += ok
        stats['cases'] += 1
        stats['roots'] += len(roots)
        stats['edges'] += len(edges)
        stats['disconnected_cases'] += len(roots) > 1
    print(g.q, n, k, stats)

def tests():
    U = list(permutations(range(5), 3))
    cases = []
    for h in [60, 45, 32, 24, 16, 12]:
        for j in range(5):
            H = rng.sample(U, h)
            pairs = [u.index(j) + 1 if j in u else 0 for u in H]
            d = {a: i for i, a in enumerate(sorted(set(pairs)))}
            cases.append((H, [d[i] for i in pairs]))
    shiftcheck(Algebra(group(3, False), 6), 5, 3, cases)
    U = list(permutations(range(6), 3))
    cases = []
    for t in range(200):
        h = rng.randint(6, 23)
        H = rng.sample(U, h)
        r = rng.randint(1, 5)
        cases.append((H, list(range(r)) + rng.choices(range(r), k=h - r)))
    shiftcheck(Algebra([[0, 1], [1, 0]], 2), 6, 3, cases)

def conjugate(g, b, p, x):
    return g.m[g.m[g.power(b, p)][x]][g.power(b, -p)]

# Both paths use the same arbitrary terminal label.
def shifts(g):
    local = Random(451)
    for k in (3, 10, 31, 50):
        for _ in range(500):
            p = local.randrange(min(g.e, k))
            z = [local.randrange(g.q) for j in range(k + p + 2)]
            C = list(range(2, k + p + 2))
            A = C[:p]
            B = C[p:k - 1]
            D = C[k - 1:]
            target = local.randrange(g.q)

            def head(index):
                x = target
                for i, j in reversed(list(zip(A + [index], D))):
                    x = g.word([z[i], x, g.inv[z[j]]])
                return x
            ratio = g.word([head(1), g.inv[head(0)]])
            assert ratio == g.word([g.val(z, A + [1] + B), g.inv[g.val(z, A + [0] + B)]])
    print('Paired paths', g.q, g.e, 2000)

# Use the true products in the recurrence below.
def phases(g):
    counts = Counter()
    for k in (3, 9, 21, 30, 31, 39, 61, 97):
        n = k + 5
        for t in range(20):
            z = [rng.randrange(g.q) if t % 5 or i % 11 == 0 else 0 for i in range(n)]
            if t == 0:
                z = [z[0]] * n
            data = []
            for p in range(min(g.e, k)):
                layer = [0]
                for i in range(1, n):
                    w = rng.sample([j for j in range(1, n) if j != i], k - 1)
                    A = w[:p]
                    h = g.val(z, A + [i] + w[p:])
                    f = g.val(z, A + [0] + w[p:])
                    B = g.word((data[d][j] for d, j in enumerate(A)))
                    v = g.word([g.inv[B], h, g.inv[f], B])
                    assert v == conjugate(g, z[0], p, g.word([z[i], g.inv[z[0]]]))
                    layer.append(v)
                    counts['phases'] += 1
                data.append(layer)
            R = rng.sample(range(n), k)
            b_k = g.m[g.inv[g.word((data[d % g.e][j] for d, j in enumerate(R)))]][g.val(z, R)]
            assert b_k == g.power(z[0], k)
            allowed = [c for c in range(g.q) if g.power(c, k) == b_k and all((conjugate(g, c, p, data[0][i]) == x for p, v in enumerate(data) for i, x in enumerate(v)))]
            assert z[0] in allowed
            counts['multiples'] += len(allowed) > 1
            for c in allowed:
                z1 = [g.m[v][c] for v in data[0]]
                for _ in range(5):
                    w = rng.sample(range(n), k)
                    assert g.val(z1, w) == g.val(z, w)
                    counts['rows'] += 1
            counts['cases'] += 1
    print(g.q, g.e, counts)
if __name__ == '__main__':
    tests()
    shifts(Algebra(G, 30))
    shifts(Algebra(C, 60))
    phases(Algebra(G, 30))
    phases(Algebra(C, 60))
