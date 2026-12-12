"""Constructions for the proofs. Logical variables are numbered from one."""
from collections import Counter
import random


def module(F, gate, start):
    """Each clause in the 3-CNF F is a triple of nonzero signed integers."""
    top = start
    rows = []
    pos = {}
    for i in sorted({abs(lit) for c in F for lit in c}):
        pos[i], pos[-i] = top+1, top+2
        top += 2
        rows.append((pos[i], pos[-i], -gate))
    for c in F:
        if len(c) != 3 or 0 in c:
            raise ValueError("Expected three nonzero literals")
        t, u, v, h = range(top+1, top+5)
        top += 4
        rows.extend([(t, u, -h), (h, v, -gate)])
        for a, lit in zip((t, u, v), c):
            top += 1
            rows.append((a, -pos[lit], top))
    return rows, pos, top


def build(F, k=5, bypass=False):
    """Column 1 is the mark. Its target value is one."""
    if k < 3 or k%2 != 1:
        raise ValueError("Expected an odd length of at least three")
    B, pos, top = module(F, 2 if bypass else 1, 5 if bypass else 1)
    if bypass:
        B = [(2, 3, -1), (3, 4, 5)] + B
    v = list(range(top+1, top+1+k))
    d = list(range(top+1+k, top+1+2*k))
    w = list(range(top+1+2*k, top+1+3*k))
    rows = B + [(d[i], -1, w[i]) for i in range(k)]
    rows += [(d[i], v[i], v[(i+1)%k]) for i in range(k)]
    return rows, pos, len(B), (v, d, w)


def probe(parts, i, bypass=False):
    v, d, w = parts
    x = dict.fromkeys(range(1, max(w)+1), 0)
    if bypass:
        x[4] = 1
    for j in range(len(v)):
        x[v[(i+1+j)%len(v)]] = j%2
    return x


def defects(rows, x):
    return {i for i, row in enumerate(rows)
            if sum(x[abs(l)] ^ int(l < 0) for l in row) != 1}


def extract(F, k, T):
    """Extract a witness by passing dictionaries of bits to the supplied transfer T."""
    rows, pos, _, parts = build(F, k)
    for i in range(k):
        y = T(probe(parts, i))
        if not isinstance(y, dict):
            continue
        sol = {j: y.get(pos[j], 0) for j in pos if j > 0}
        if set(sol.values()) <= {0, 1} and all(
            any(sol[abs(l)] ^ int(l < 0) for l in c) for c in F
        ):
            return sol
    return None


def split(rows):
    """Limit degree to three using cycles of implications encoded by triples."""
    degree = Counter(abs(a) for r in rows for a in r)
    top = max(degree)
    cycles = []
    copies = {}
    for v, d in degree.items():
        copies[v] = [v]
        if d > 3:
            copies[v] += list(range(top+1, top+d))
            top += d-1
            for a, b in zip(copies[v], copies[v][1:] + [v]):
                top += 1
                cycles.append((a, -b, top))
    out = []
    for r in rows:
        out.append(tuple((1 if a > 0 else -1) *
                         (copies[abs(a)].pop() if degree[abs(a)] > 3 else abs(a)) for a in r))
    return out+cycles


def cubic(rows, seed=0):
    """Triple the rows and add copy trees. Return labels for the tests as well."""
    vs = sorted({abs(a) for r in rows for a in r})
    base = [(v, -v) for v in vs] + list(rows)
    count = Counter(a for r in base for a in r)
    links, labels, pool, root = [], [], {}, {}
    for a, d in count.items():
        root[a] = len(labels)
        pool[a] = [len(labels)] * 3
        labels.append(a)
        for _ in range(d-1):
            t = len(labels)
            links += [(pool[a].pop(), t), (t, t+1), (t, t+2)]
            labels += [-a, a, a]
            pool[a].extend([t+1, t+1, t+2, t+2])
    rr = links + [tuple(pool[a].pop() for a in row) for row in base*3]
    rng = random.Random(seed)
    perm = list(range(len(labels)))
    rng.shuffle(perm)
    rr = [tuple(perm[v] for v in rng.sample(r, len(r))) for r in rr]
    rng.shuffle(rr)
    return rr, {a:perm[i] for a,i in root.items()}, {perm[i]:a for i,a in enumerate(labels)}


def cycle_pairs(k):
    """Family attaining the exact bound on the number of modified pairs."""
    if k < 3 or k%2 != 1:
        raise ValueError("Expected an odd cycle of length at least three")
    v = list(range(2, 2+k))
    pairs = [(2+k+2*j, 3+k+2*j) for j in range(k)]
    rows = [(1,v[i],v[(i+1)%k]) for i in range(k)] + [(1,a,b) for a,b in pairs]
    return rows, pairs


def optimal(k, w, x):
    """Attain R+w=k. Each support is a set of row indices."""
    if not 0 <= w <= k:
        raise ValueError("Width out of range")
    rows, pairs = cycle_pairs(k)
    supports = [set() for _ in range(k)] + [
        {(j+t)%k for t in range(w)} for j in range(k)]
    y = dict.fromkeys(x,0)
    y[1] = 1
    if x[1] == 0:
        i = min(defects(rows[:k],x))
        for j,(a,b) in enumerate(pairs):
            if i in supports[k+j]:
                y[a], y[b] = x[a], x[b]
    return y, supports


def solve_target(F, k, assignment):
    """Build an actual solution of the full system with marked bit one."""
    rows, pos, s, (_,d,_) = build(F,k)
    x = dict.fromkeys(range(1, max(abs(a) for r in rows for a in r)+1),0)
    x[1] = 1
    for v in d:
        x[v] = 1
    for l,a in pos.items():
        x[a] = assignment[abs(l)] ^ int(l<0)
    for i,c in enumerate(F):
        j = next(j for j,l in enumerate(c) if x[pos[l]])
        base = len(pos)//2 + 5*i
        t,u,hneg = rows[base]
        v = rows[base+1][1]
        x[-hneg] = int(j<2)
        x[(t,u,v)[j]] = 1
        for r in range(3):
            x[rows[base+2+r][2]] = x[pos[c[r]]] - int(r==j)
    if defects(rows,x):
        raise ArithmeticError("Invalid target construction")
    return x
