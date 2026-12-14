"""Recover graph constraints from mixed Boolean equations over F2.

The decoders see only a dimension and polynomials. A returned chart has
to pass its own verification. None is an abstention, never a refutation.

For the polar space B, stabilizer computes the vector space D of matrices T
such that T^t b + b T belongs to B for every b in B. An invertible affine
change of coordinates conjugates D. For raw graph equations the local
blocks of B are multiples of J (the two-bit swap), its edge blocks are
arbitrary symmetric 2-by-2 matrices and all other blocks vanish.

Assume that for each oriented edge i,k there is a neighbour j of i distinct
from and nonadjacent to k. Testing a local J kills off-diagonal T blocks
between non-neighbours. Testing the identity on edge j,i then kills T[i,k]
by examining block j,k. Symmetry on every edge forces the diagonal blocks
to differ by scalars, giving one common matrix per component plus vertex
scalars. The centre separates vertices. Once split, polynomial membership
identifies the missing local state and the matching of colours on each edge.

Cycles of length r >= 6 also admit recovery after quadratic closure.
See check_graphs.cycle_check for the invariant and finite semantic tests.
"""
from dataclasses import dataclass
from itertools import combinations, product

import model as kr
from model import (
    GF, ONE, ZERO, add_all, defect_rows, form, kernel, mul, positions,
)


def independent_vectors(vectors):
    g = GF()
    for a in vectors:
        g.append(a)
    return tuple(a for a, _ in g.rows.values())


class PolyRows:
    """Degree-ordered packing, shared pivot order for all membership tests."""
    def __init__(self, P, n, degree=2):
        terms = [sum(1 << j for j in c)
                 for d in range(degree+1) for c in combinations(range(n), d)]
        self.terms = terms
        self.index = {a:b for b, a in enumerate(terms)}
        self.gf = GF()
        for p in P:
            self.gf.append(self.encode(p))

    def encode(self, p):
        return sum(1 << self.index[a] for a in p)

    def decode(self, u):
        return frozenset(self.terms[j] for j in positions(u))

    def has(self, p):
        return not self.gf.reduce(self.encode(p))[0]


def equal_spaces(P, Q):
    P, Q = tuple(P), tuple(Q)
    n = max((u.bit_length() for p in (P+Q) for u in p), default=0)
    left, right = PolyRows(P, n), PolyRows(Q, n)
    return (len(left.gf.rows) == len(right.gf.rows)
            and all(left.has(p) for p in Q))


def close_three(P, n):
    """Intersect the span of Q and all z_i Q with degree at most two."""
    rows = PolyRows(P, n, 3)
    # Use independent inputs. Repeated monomials cancel modulo two.
    pivots = [a for a, _ in rows.gf.rows.values()]
    for a in pivots:
        p = rows.decode(a)
        for i in range(n):
            one = 1 << i
            rows.gf.append(add_all(1 << rows.index[t | one] for t in p))
    cut = 1 + n + n*(n-1)//2
    return tuple(rows.decode(p) for j, (p, _) in rows.gf.rows.items() if j < cut)


def substitute(p, forms):
    result = ZERO
    for term in p:
        t = ONE
        for i in positions(term):
            t = mul(t, form(forms[i]))
        result ^= t
    return result


def transform(P, forms):
    """Perform one affine substitution on a family of quadratic polynomials."""
    pack = PolyRows((), len(forms))
    cache = {}
    out = []
    for p in P:
        x = 0
        for t in p:
            if t not in cache:
                cache[t] = pack.encode(substitute((t,), forms))
            x ^= cache[t]
        out.append(pack.decode(x))
    return tuple(out)


def unmix(forms):
    """Inverse affine coordinate change y_i = forms[i](x)."""
    g = GF()
    for i, f in enumerate(forms):
        if not g.append(f >> 1, (2 << i) ^ (f & 1)):
            raise ValueError('Singular change of coordinates')
    if len(g.rows) != len(forms):
        raise ValueError('Singular change of coordinates')
    inverse = []
    for i in range(len(forms)):
        a, b = g.rows[i]
        inverse.append(b ^ add_all(inverse[j] for j in positions(a ^ (1 << i))))
    return tuple(inverse)


def unit(n):
    return tuple(1 << i for i in range(n))


def pullback(matrix, form_mask):
    return add_all(matrix[i] for i in positions(form_mask))


def multiply(A, B):
    return tuple(pullback(B, a) for a in A)


def plus(A, B):
    return tuple(a ^ b for a, b in zip(A, B))


def pairs(n):
    return tuple((i, j) for j in range(n) for i in range(j))


def polar(P, n):
    """The coefficient of z_i*z_j is the off-diagonal entry B_ij."""
    index = {(1 << i) | (1 << j): k for k, (i, j) in enumerate(pairs(n))}
    return independent_vectors(sum(1 << index[a] for a in p if a.bit_count() == 2) for p in P)


def alternating(mask, slots, n):
    rows = [0]*n
    for t in positions(mask):
        i, j = slots[t]
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    return tuple(rows)


def stabilizer(B, n):
    """All T with T^t b + b T in B for all b in B. No enumeration of bases."""
    slots = pairs(n)
    ann = [alternating(h, slots, n) for h in kernel(B, len(slots))]
    tests = GF()
    for v in B:
        b = alternating(v, slots, n)
        cols = [(i*n, tuple(positions(row))) for i, row in enumerate(b) if row]
        for h in ann:
            # Coefficient on T_ik is sum_j b_ij h_jk.
            row = 0
            for base, js in cols:
                s = 0
                for j in js:
                    s ^= h[j]
                row |= s << base
            if row:
                tests.append(row)
    width = (1 << n)-1
    return tuple(tuple((z >> (n*i)) & width for i in range(n))
                 for z in kernel((a for a, _ in tests.rows.values()), n*n))


def split_lines(D, n, block=1):
    """Joint dual eigenspaces for a split diagonal stabilizer."""
    parts = [unit(n)]
    for T in D:
        if multiply(T, T) != T:
            return None
        new = []
        for part in parts:
            im = [pullback(T, x) for x in part]
            yes = independent_vectors(im)
            no = independent_vectors(a ^ b for a, b in zip(part, im))
            if len(yes)+len(no) != len(part):
                return None
            if len(independent_vectors(part + yes + no)) != len(part):
                return None
            new += [p for p in (yes, no) if p]
        parts = new
    if len(parts)*block != n or any(len(p) != block for p in parts):
        return None
    return tuple(part[0] for part in parts) if block == 1 else tuple(parts)


def channel(D, n):
    """Find a half-dimensional projector and a map interchanging its halves.
    The cycle theorem gives dim D=4. There are exactly 16 elements to try."""
    if len(D) != 4 or n % 2:
        return None
    mats = [tuple([0]*n)]
    for T in D:
        mats += [plus(A, T) for A in mats]
    eye = unit(n)
    for project in mats:
        if multiply(project, project) != project:
            continue
        first = independent_vectors(project)
        if len(first)*2 != n:
            continue
        for swap in mats:
            if multiply(swap, swap) != eye:
                continue
            if multiply(project, swap) != multiply(swap, plus(eye, project)):
                continue
            second = tuple(pullback(swap, a) for a in first)
            if len(independent_vectors(first+second)) == n:
                return first, second
    return None


def intersect_first(B, size):
    """Edge order groups the first coordinates into an initial bit interval."""
    cut = size*(size-1)//2
    return tuple(b for b in independent_vectors(B) if b.bit_length() <= cut)


def project_lines(P, n):
    if n < 12 or n%2:
        return None
    B = polar(P, n)
    D = stabilizer(B, n)
    halves = channel(D, n)
    if halves is None:
        return None
    a, b = halves
    r = len(a)
    inv = unmix(tuple(v << 1 for v in a+b))
    transformed = transform(P, inv)
    first = intersect_first(polar(transformed, n), r)
    if len(first) != r:
        return None
    lines = split_lines(stabilizer(first, r), r)
    if not lines:
        return None
    return tuple((pullback(a, x), pullback(b, x)) for x in lines)


def derive_graph(P, lines):
    member = PolyRows(P, 2*len(lines)).has
    charts = local_indicators(member, lines)
    if not charts:
        return None
    edges = []
    for i, j in combinations(range(len(charts)), 2):
        bad = [(c, d) for c in range(3) for d in range(3)
               if member(mul(form(charts[i][c]), form(charts[j][d])))]
        if bad:
            if bad != [(0, 0), (1, 1), (2, 2)]:
                return None
            edges.append((i, j))
    return Chart(tuple(charts), tuple(edges))


def ordering(n, edges):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        if not 0 <= i < j < n:
            return None
        adj[i].add(j)
        adj[j].add(i)
    if len(edges) != n or any(len(s) != 2 for s in adj):
        return None
    route = [0, min(adj[0])]
    while len(route) < n:
        v = next(iter(adj[route[-1]] - {route[-2]}))
        if v in route:
            return None
        route.append(v)
    return tuple(route) if 0 in adj[route[-1]] else None


def graph_equations(vertices, edges):
    result = [mul(form(f[0]), form(f[1])) for f in vertices]
    for i, j in edges:
        result.extend(mul(form(vertices[i][c]), form(vertices[j][c])) for c in range(3))
    return tuple(result)


@dataclass(frozen=True)
class Chart:
    vertices: tuple
    edges: tuple

    def point(self, colours):
        forms = tuple(x for triple in self.vertices for x in triple[:2])
        bits = sum(1 << (2*i+c) for i, c in enumerate(colours) if c < 2)
        return sum(kr.val(f, bits) << j for j, f in enumerate(unmix(forms)))

    def witness(self):
        order = ordering(len(self.vertices), self.edges)
        colours = [0]*len(order)
        for t, i in enumerate(order):
            colours[i] = t%2
        if len(order)%2:
            colours[order[-1]] = 2
        return self.point(colours)

    def decode(self, z):
        out = []
        for triple in self.vertices:
            flags = [kr.val(f, z) for f in triple]
            if sum(flags) != 1:
                return None
            out.append(flags.index(1))
        if any(out[i] == out[j] for i, j in self.edges):
            return None
        return tuple(out)


def verify_chart(Q, n, chart):
    """Independent certificate. Uses no algebra discovery or colour assignment.
    Test inclusions into each other's degree-three consequences."""
    V = chart.vertices
    if 2*len(V) != n or n < 12 or not ordering(len(V), chart.edges):
        return False
    if any(len(x) != 3 or x[0] ^ x[1] ^ x[2] != 1 for x in V):
        return False
    if any(not 0 <= f < 1 << (n+1) for x in V for f in x):
        return False
    if len(independent_vectors(f >> 1 for v in V for f in v[:2])) != n:
        return False
    equivalent = graph_equations(V, chart.edges)
    a = PolyRows(close_three(Q, n), n)
    b = PolyRows(close_three(equivalent, n), n)
    return all(a.has(p) for p in equivalent) and all(b.has(p) for p in Q)


def recover_cycle(n, Q):
    """Input is only n and Boolean polynomials, with no labelling."""
    if n < 12 or n%2:
        return None
    P = close_three(Q, n)
    if len(P) != 5*(n//2):
        return None
    lines = project_lines(P, n)
    if lines is None:
        return None
    chart = derive_graph(P, lines)
    if chart is None or not verify_chart(Q, n, chart):
        return None
    return chart


def center(D, n):
    """Elements of D commuting with all of D, by homogeneous equations."""
    equations = GF()
    for b in D:
        comm = [plus(multiply(a, b), multiply(b, a)) for a in D]
        for i in range(n):
            col = [0]*n
            for t, mat in enumerate(comm):
                for j in positions(mat[i]):
                    col[j] |= 1 << t
            for mask in col:
                if mask:
                    equations.append(mask)
    return tuple(tuple(add_all(D[k][i] for k in positions(c)) for i in range(n))
                 for c in kernel((h for h, _ in equations.rows.values()), len(D)))


def adjacency(r, edges):
    adj = [set() for _ in range(r)]
    for i, j in edges:
        if not (0 <= i < j < r) or j in adj[i]:
            return None
        adj[i].add(j)
        adj[j].add(i)
    return adj


def private_neighbours(adj):
    # For each ordered edge i,k a witness j~i with j!=k and j!~k.
    return all(adj[i]-adj[k]-{k} for i in range(len(adj)) for k in adj[i])


def local_indicators(member, lines):
    triples = []
    for a, b in lines:
        missing = []
        for x, y in product(range(2), repeat=2):
            f, g = (a << 1) ^ (x ^ 1), (b << 1) ^ (y ^ 1)
            if member(mul(form(f), form(g))):
                missing.append((f, g))
        if len(missing) != 1:
            return None
        f, g = missing[0]
        triples.append((f, g, f ^ g ^ 1))
    return tuple(triples)


def verify_raw(Q, n, chart):
    """A positive certificate works unconditionally, with no promise on Q."""
    V = chart.vertices
    if n != 2*len(V) or adjacency(len(V), chart.edges) is None:
        return False
    if any(len(x) != 3 or x[0] ^ x[1] ^ x[2] != 1 for x in V):
        return False
    if any(not 0 <= f < 1 << (n+1) for x in V for f in x):
        return False
    if len(independent_vectors(f >> 1 for v in V for f in v[:2])) != n:
        return False
    return equal_spaces(Q, graph_equations(V, chart.edges))


def recover_raw(n, Q):
    """Decode the raw graph equations by the center, with no solution oracle."""
    if n < 2 or n%2:
        return None
    r = n//2
    D = stabilizer(polar(Q, n), n)
    # Under the promise D has r+3c dimensions, c the component count.
    if not r+3 <= len(D) <= 4*r:
        return None
    Z = center(D, n)
    if len(Z) != r:
        return None
    lines = split_lines(Z, n, 2)
    if not lines:
        return None
    member = PolyRows(Q, n).has
    triples = local_indicators(member, lines)
    if not triples:
        return None
    edges = []
    links = [{} for _ in triples]
    for i, j in combinations(range(r), 2):
        bad = [(c, d) for c, d in product(range(3), repeat=2)
             if member(mul(form(triples[i][c]), form(triples[j][d])))]
        if not bad:
            continue
        if (len(bad) != 3 or len({c for c, d in bad}) != 3
                or len({d for c, d in bad}) != 3):
            return None
        edges.append((i, j))
        links[i][j] = dict(bad)
        links[j][i] = {d:c for c, d in bad}
    # Each edge determines a matching between the local names of the colours.
    perm = {}
    for root in range(r):
        if root in perm:
            continue
        perm[root] = (0, 1, 2)
        todo = [root]
        while todo:
            i = todo.pop()
            for j, mapping in links[i].items():
                want = tuple(mapping[c] for c in perm[i])
                if j not in perm:
                    perm[j] = want
                    todo.append(j)
                elif perm[j] != want:
                    return None
    V = tuple(tuple(triples[i][c] for c in perm[i]) for i in range(r))
    chart = Chart(V, tuple(edges))
    return chart if verify_raw(Q, n, chart) else None


def compass(chart):
    """Recognize private 4-cycles, each meeting the core at its sole hub.
    Promise for the test: connected core of size >=2, each vertex decorated."""
    adj = adjacency(len(chart.vertices), chart.edges)
    if adj is None:
        return None
    hubs = {i for i, row in enumerate(adj) if len(row) > 2}
    if not hubs or any(len(row) < 2 for row in adj):
        return None
    outside = set(range(len(adj)))-hubs
    used = set()
    petals = []
    for v in sorted(hubs):
        if not (adj[v] & outside):
            return None
        for a in sorted(adj[v] & outside):
            if a in used:
                continue
            b, = adj[a]-{v}
            if b not in outside:
                return None
            c, = adj[b]-{a}
            if c not in outside or adj[c] != {v, b}:
                return None
            if len({a, b, c}) != 3 or used & {a, b, c}:
                return None
            used.update([a, b, c])
            petals.append((v, a, b, c))
    if used != outside:
        return None
    return tuple(petals)


def compose(f, forms):
    return (f & 1) ^ add_all(forms[i] for i in positions(f >> 1))


def square_map(chart):
    """Return a globally idempotent affine map in the input coordinates.
    Per square v-a-b-c-v: b=2 and a=c=(1 if v=0 else 0)."""
    petals = compass(chart)
    if petals is None:
        return None
    V = chart.vertices
    x = [t[:2] for t in V]
    for v, a, b, c in petals:
        x[a] = x[c] = (V[v][0] ^ 1, V[v][0])
        x[b] = (0, 0)
    inv = unmix(tuple(f for v in V for f in v[:2]))
    updated = tuple(f for pair in x for f in pair)
    return tuple(compose(f, updated) for f in inv)


def verify_map(Q, n, h, targets=()):
    """Check idempotence, preservation of equations and zero target flags."""
    if not h or len(h) != n or any(not 0 <= f < 1 << (n+1) for f in h):
        return False
    if tuple(compose(f, h) for f in h) != h:
        return False
    if any(compose(f, h) != 0 for f in targets):
        return False
    member = PolyRows(Q, n).has
    return all(member(p) for p in transform(Q, h))


def safe_batch(E, mixed, back, chart):
    """Translate a verified map back to lesson bits; select four per square."""
    petals = compass(chart)
    if not petals:
        return None
    raw = tuple(defect_rows(E).values())
    if (len(back) != E.n or len(independent_vectors(f >> 1 for f in back)) != E.n
            or not equal_spaces(transform(raw, back), mixed)):
        return None
    h = square_map(chart)
    index = {compose(E.forms[i], back):i for pair in E.pairs for i in pair}
    V = chart.vertices
    wanted = tuple(f for v, a, b, c in petals for f in (V[a][2], V[b][0], V[b][1], V[c][2]))
    if any(f not in index for f in wanted) or not verify_map(mixed, E.n, h, wanted):
        return None
    ids = tuple(index[f] for f in wanted)
    if len(set(ids)) != len(wanted):
        return None
    return h, ids


def binary_face(Q, n):
    """Seek a face of solutions by cubic consequences and pure literals.
    The final substitution is a separate sufficient certificate for the face.
    On a mixed formula this may abstain even if some solution exists."""
    P = close_three(Q, n)
    rows = PolyRows(P, n)
    if rows.has(ONE):
        return None
    tests = []
    banned = []
    for d in (1, 2):
        for sites in combinations(range(n), d):
            for vals in product((0, 1), repeat=d):
                p = ONE
                for i, v in zip(sites, vals):
                    p = mul(p, form((2 << i) ^ (1 ^ v)))
                if rows.has(p):
                    tests.append(p)
                    banned.append(tuple(zip(sites, vals)))
    if not equal_spaces(P, tests):
        return None
    h = [2 << i for i in range(n)]
    while banned:
        if () in banned:
            return None
        forced = [a[0] for a in banned if len(a) == 1]
        if forced:
            i, v = max(forced)
        else:
            literals = {item for pair in banned for item in pair}
            pure = [(i, v) for i, v in literals if (i, 1 ^ v) not in literals]
            if not pure:
                return None
            i, v = max(pure)
        h[i] = v ^ 1
        banned = [tuple(item for item in a if item[0] != i) for a in banned if (i, v) not in a]
    if any(transform(Q, h)):
        return None
    return tuple(h)
