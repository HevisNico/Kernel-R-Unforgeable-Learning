"""Verify the Brisbane lower bound, a restricted optimum and a universal bound.

Python 3.10+ and only the standard library are needed. All ordering conventions
are fixed in this file. No optimization software is used for verification.
"""
import argparse
import csv
import json
from itertools import combinations, product
from pathlib import Path


def check(ok, message):
    if not ok:
        raise ValueError(message)


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b


N = 127
V = set(range(N))
PINS = {13, 113}
MATCH = {7, 14, 15, 17, 27, 33, 36, 44, 53, 55, 57, 65, 76, 80, 84, 88, 95,
         99, 105, 112, 117, 121}


def graph(path):
    adj = [set() for _ in V]
    with (path/'brisbane.csv').open(encoding='ascii') as f:
        rows = list(csv.reader(f))[1:]
    for row in rows:
        a, b = map(int, row)
        check(0 <= a < b < N and b not in adj[a], 'invalid or repeated edge')
        adj[a].add(b)
        adj[b].add(a)
    check(len(rows) == 144 and {i for i in V if len(adj[i]) == 1} == PINS, 'graph')
    # Independently compare every edge to the archived row-and-connector layout.
    starts = [0,18,37,56,75,94,112]
    expected = {(q,q+1) for a,b in [(0,13),(18,32),(37,51),(56,70),
                                    (75,89),(94,108),(113,126)] for q in range(a,b)}
    for r in range(6):
        for j in range(4):
            x = 4*j + 2*(r % 2)
            v = 14 + 19*r + j
            expected.update([(starts[r]+x, v), (v, starts[r+1]+x)])
    check(expected == {(a,b) for a in V for b in adj[a] if a < b}, 'snapshot')
    balls = [{i}.union(ns, *(adj[j] for j in ns)) for i,ns in enumerate(adj)]
    primary = {4}
    while True:
        new = set.union(*(balls[u]-adj[u] for u in primary))
        if new == primary:
            break
        primary = new
    mid = V-primary-PINS
    check((len(primary),len(mid)) == (54,71), 'subdivision counts')
    check(all(len(adj[e]) == 2 and adj[e] <= primary for e in mid), 'midpoints')
    edges = [tuple(sorted(adj[e])) for e in mid]
    check(len(set(edges)) == 71 and all(not (adj[u] & primary) for u in primary),
          'simple underlying graph')
    neighbors = {u: (balls[u] & primary)-{u} for u in primary}
    check(all(len(ns) in (2,3) for ns in neighbors.values()), 'degrees')
    # Distinct primary neighbors of u meet only at u in the physical two-balls.
    for u in primary:
        for i,j in combinations(neighbors[u],2):
            check(balls[i] & balls[j] == {u}, 'single-site intersection')
    return adj, balls, primary, mid, neighbors


def general_code(vertices, edges, matching):
    """Build the matching-criterion witness on a simple underlying graph.

    A pair (u,v) with u < v labels the subdivision site of the edge uv.
    Columns are binary integers, with row centers returned in bit order.
    """
    vertices = sorted(vertices)
    edges = {tuple(sorted(e)) for e in edges}
    matching = {tuple(sorted(e)) for e in matching}
    check(matching <= edges, 'unknown edge')
    near = {v: set() for v in vertices}
    partner = {}
    for u,v in edges:
        check(u != v and u in near and v in near, 'simple graph')
        near[u].add(v)
        near[v].add(u)
        if (u,v) in matching:
            check(u not in partner and v not in partner, 'not a matching')
            partner[u] = partner[v] = (u,v)
    for u,v in combinations(vertices,2):
        check(len(near[u] & near[v]) <= int(v not in near[u]), 'short cycle')
    exposed = {v: near[v] - partner.keys() for v in vertices}
    special = {}
    for v in vertices:
        check(len(near[v]) >= 2, 'minimum degree')
        check(len(exposed[v]) <= int(v in partner), 'exposure')
        if len(near[v]) == 2 and exposed[v]:
            w, = near[v] - exposed[v]
            check(not exposed[w], 'degree-two obstruction')
            special[v] = w
    centers = vertices + sorted(matching)
    e = {q: 1 << i for i,q in enumerate(centers)}
    output = {}
    for v in vertices:
        mask = sum(e[w] for w in near[v] if w in partner)
        if v in partner:
            output[v] = (e[v] ^ e[partner[v]], mask ^ (((len(near[v])-1) % 2)*e[v]))
        else:
            output[v] = (e[v], mask)
    for a in sorted(edges):
        u,v = a
        if a in matching:
            output[a] = (e[a], e[u] ^ e[v])
        elif u in partner and v in partner:
            output[a] = (e[u] ^ e[v], e[partner[u]] ^ e[partner[v]])
        else:
            if u in partner:
                u,v = v,u
            output[a] = (e[v], e[u] ^ e[partner[v]])
    # Each exceptional edge is oriented from the degree-two endpoint.
    for v,w in special.items():
        u, = exposed[v]
        f = e[partner[v]]
        output[v] = (f, e[u] ^ e[w])
        output[w] = (e[w] ^ f, output[w][1] ^ e[w])
        output[partner[v]] = (e[v], e[v] ^ e[w])
        output[tuple(sorted((u,v)))] = (e[v] ^ f, e[u] ^ e[v])
    return centers, output


def test_family(t):
    cycle = {(i,i+1) for i in range(3*t-1)} | {(0,3*t-1)}
    edges = cycle | {(i+j*t,3*t+i) for i in range(t) for j in range(3)}
    matching = {(i,i+1) for i in range(0,3*t,2)}
    verify_matching(range(4*t), edges, matching, 10*t, 9*t//2)


def test_regular(b, length):
    """Use b copies of a bipartite graph on 2*length labeled vertices."""
    check(b >= 3 and length > 2**(b-1), 'regular parameters')
    edges, matching = set(), set()
    for c in range(b):
        offset = c*2*length
        for i in range(length):
            for j in range(b-1):
                right = (i+2**j-1) % length
                edge = (offset+i, offset+length+right)
                edges.add(edge)
                if j == 0:
                    matching.add(edge)
        for i in range(2*length):
            edges.add((offset+i, 2*b*length+i))
    vertices = range((b+1)*2*length)
    degrees = [0]*len(vertices)
    for u,v in edges:
        degrees[u] += 1
        degrees[v] += 1
    check(set(degrees) == {b}, 'regular degree')
    verify_matching(vertices, edges, matching, (b+1)*(b+2)*length, b*b*length)


def verify_matching(vertices, edges, matching, n, k):
    centers,cols = general_code(vertices, edges, matching)
    near = {q: {q} for q in cols}
    for a in edges:
        for u in a:
            near[u].add(a)
            near[a].add(u)
    syndromes = set()
    basis = {}
    wedge = [0]*len(centers)
    for q,(x,z) in cols.items():
        local = set.union(*(near[j] for j in near[q]))
        check(all(centers[i] in local for i in bits(x | z)), 'general radius')
        syndromes.update((x,z,x ^ z))
        for value in (x,z):
            b = reduce_row(value, basis)
            if b:
                basis[b.bit_length()-1] = b
        for i in bits(x):
            wedge[i] ^= z
        for i in bits(z):
            wedge[i] ^= x
    check(not any(wedge) and 0 not in syndromes and len(syndromes) == 3*len(cols),
          'general commutation and distinctness')
    check(len(cols) == n and len(centers) == len(basis) == n-k, 'family rank')
    # Test the X part of every logical triple against the projected row space.
    xrows = [0]*len(centers)
    positions = {q:i for i,q in enumerate(cols)}
    for q,(x,z) in cols.items():
        for i in bits(x):
            xrows[i] |= 1 << positions[q]
    xbasis = {}
    for value in xrows:
        r = reduce_row(value, xbasis)
        if r:
            xbasis[r.bit_length()-1] = r
    for u,v in matching:
        residual = cols[u][0] ^ cols[v][0] ^ cols[u,v][1]
        check(residual in (0, cols[u,v][0]), 'triple syndrome')
        check(reduce_row(1 << positions[u,v], xbasis), 'triple in projected span')


def construct(adj, balls, primary, mid, neighbors):
    """Apply the general theorem with subdivision sites labeled by the map."""
    name = {e:tuple(sorted(adj[e])) for e in mid}
    edges = set(name.values())
    matching = {name[e] for e in MATCH}
    verify_matching(primary, edges, matching, 125, 49)
    labels,cols = general_code(primary, edges, matching)
    for pin in sorted(PINS):
        cols[pin] = (1 << len(labels), 0)
        labels.append(pin)
    centers = sorted(primary)+sorted(MATCH)+sorted(PINS)
    x,z = zip(*(cols[name.get(q,q)] for q in range(N)))
    result = []
    for v in centers:
        i = labels.index(name.get(v,v))
        row = ''.join('IXZY'[((a >> i) & 1)+2*((b >> i) & 1)] for a,b in zip(x,z))
        result.append([v, row])
    return result


def reduce_row(p, basis):
    while p:
        i = p.bit_length()-1
        if i not in basis:
            break
        p ^= basis[i]
    return p


def lower(path, data, k):
    adj, balls, primary, mid, neighbors = data
    with (path/f'brisbane{k}.csv').open(encoding='ascii') as f:
        raw = [[int(a),b] for a,b in list(csv.reader(f))[1:]]
    if k == 49:
        check(raw == construct(*data), 'witness reconstruction')
    pins = PINS if k == 49 else {13}
    check(all(sum(1 for c,g in raw if c == i and g[i] == 'X' and g.count('I') == 126)
              == 1 for i in pins), 'fixed qubits')
    rows = []
    basis = {}
    for center, pauli in raw:
        check(len(pauli) == N and set(pauli) <= set('IXYZ'), 'Pauli alphabet')
        check({i for i,p in enumerate(pauli) if p != 'I'} <= balls[center], 'radius')
        x,z = [sum(1 << i for i,p in enumerate(pauli) if p in kind)
               for kind in ('XY','ZY')]
        for a,b in rows:
            check(((x & b) ^ (z & a)).bit_count() % 2 == 0, 'noncommuting rows')
        rows.append((x,z))
        p = reduce_row(x | (z << N), basis)
        check(p, 'dependent row')
        basis[p.bit_length()-1] = p
    check(len(basis) == N-k and len(rows) == N-k, 'rank')
    # Recompute the syndromes independently from the Pauli rows.
    errors = []
    for i in range(N):
        group = []
        for label in 'XYZ':
            x,z = (int(label in s) << i for s in ('XY','ZY'))
            syn = sum(((((x & b) ^ (z & a)).bit_count()) % 2) << j
                      for j,(a,b) in enumerate(rows))
            group.append((syn, x | (z << N), label+str(i)))
        errors.append(group)
    active = [s for q in V-pins for s,_,_ in errors[q]]
    check(0 not in active and len(set(active)) == 3*(N-len(pins)), 'active syndromes')
    zero = 0
    count = 0
    for i in range(N):
        for a,p,_ in errors[i]:
            count += 1
            if a == 0:
                zero += 1
                check(not reduce_row(p, basis), 'weight-one logical')
            for j in range(i+1,N):
                for b,q,_ in errors[j]:
                    count += 1
                    if a == b:
                        zero += 1
                        check(not reduce_row(p ^ q, basis), 'weight-two logical')
    check(count == 72390 and zero == (1 << len(pins))-1, 'low-weight enumeration')
    for i,j,h in combinations(range(N),3):
        for (a,p,l),(b,q,m),(c,r,n) in product(errors[i], errors[j], errors[h]):
            if a ^ b ^ c == 0 and reduce_row(p ^ q ^ r, basis):
                print(f'[[127,{k},3]] verified. {count} errors checked. Logical {l} {m} {n}.')
                return
    raise ValueError('no weight-three logical')


def matching_bound(data):
    """Exact enumeration of the unmatched sets surviving necessary conditions."""
    _,_,primary,_,neighbors = data
    names = sorted(primary)
    g = [sum(1 << names.index(j) for j in neighbors[u]) for u in names]
    n = len(g)
    colors = {0:0}
    todo = [0]
    while todo:
        i = todo.pop()
        for j in bits(g[i]):
            if j not in colors:
                colors[j] = 1-colors[i]
                todo.append(j)
            check(colors[j] != colors[i], 'bipartite')
    a = sum(1 << i for i in colors if not colors[i])
    b = ((1 << n)-1) ^ a
    check(len(colors) == n and a.bit_count() == b.bit_count() == 27, 'color sizes')
    forbid = []
    for i in range(n):
        mask = g[i] | (1 << i)
        for j in bits(g[i]):
            mask |= g[j]
        forbid.append(mask)
    totals = {}

    def perfect(exposed):
        owner = {}
        def augment(u):
            for v in bits(g[u] & b & ~exposed):
                if v in seen:
                    continue
                if ((g[u].bit_count() == 2 or g[v].bit_count() == 2)
                        and g[u] & exposed and g[v] & exposed):
                    continue
                seen.add(v)
                if v not in owner or augment(owner[v]):
                    owner[v] = u
                    return True
            return False
        for u in bits(a & ~exposed):
            seen = set()
            if not augment(u):
                return False
        return True

    def search(x,y,e,i,j):
        if x.bit_count() < i or y.bit_count() < j:
            return
        if not i and not j:
            totals[e.bit_count()] = totals.get(e.bit_count(), 0)+1
            check(not perfect(e), 'candidate matching left')
        elif i:
            while x.bit_count() >= i:
                v = x & -x
                x ^= v
                z = forbid[v.bit_length()-1]
                search(x & ~z, y & ~z, e | v, i-1, j)
        else:
            while y.bit_count() >= j:
                v = y & -y
                y ^= v
                search(0, y & ~forbid[v.bit_length()-1], e | v, 0, j-1)

    # Disjoint closed neighborhoods, each of size at least three, give |E| <= 18.
    for j in range(6,10):
        search(a,b,0,j,j)
    check(totals == {12:145049, 14:1121}, 'exposed-set counts')
    print('Restricted optimum 49. Exposed sets checked:', totals)


def cover_matrix(n, supports, tests):
    """Build the bound for any family of supports and any test-pair graph.

    Label vertices 0 through n-1. The output is (ordered pairs, columns).
    Support columns follow input order, then sites, sorted pairs and triangles.
    """
    pairs = sorted({tuple(sorted(pair)) for pair in tests})
    larger = [set() for _ in range(n)]
    for i,j in pairs:
        check(0 <= i < j < n, 'invalid test pair')
        larger[i].add(j)
    triples = [(i,j,k) for i,j in pairs for k in sorted(larger[i] & larger[j])]
    # Columns are (cost, cap, sparse [(constraint index, contribution)]).
    out = []
    for ball in supports:
        out.append((1,4,[(i,1) for i,(u,v) in enumerate(pairs)
                         if u in ball or v in ball]))
    for j in range(n):
        out.append((1,1,[(i,2) for i,t in enumerate(pairs) if j in t]))
    for block in pairs+triples:
        col = []
        for i,(u,v) in enumerate(pairs):
            count = (u in block)+(v in block)
            if count:
                col.append((i,count+int(count == 2 and len(block) == 3)))
        out.append((len(block)-1,1,col))
    return pairs, out


def upper(path, data):
    """Check local covers by integer arithmetic, with no numerical tolerances."""
    balls = data[1]
    tests = [(i,j) for i,j in combinations(range(N),2) if j in balls[i]]
    pairs,cols = cover_matrix(N, balls, tests)
    check(len(pairs) == 341 and len(cols) == 828, 'cover dimensions')
    tree = json.loads((path/'cover.json').read_text(encoding='ascii'))
    scale = 10**9
    lo = [0]*len(cols)
    hi = [b for _,b,_ in cols]
    leaves = []

    def node(z):
        if len(z) == 4:
            j,r,left,right = z
            check(type(j) is int and type(r) is int and 0 <= j < len(cols)
                  and lo[j] <= r < hi[j], 'invalid branch')
            l,h = lo[j],hi[j]
            hi[j] = r
            node(left)
            lo[j],hi[j] = r+1,h
            node(right)
            lo[j] = l
            return
        check(len(z) == 341 and all(type(t) is int and t >= 0 for t in z), 'leaf')
        value = 4*sum(z)
        for j,(cost,cap,col) in enumerate(cols):
            price = scale*cost-sum(z[i]*v for i,v in col)
            value += price*(lo[j] if price >= 0 else hi[j])
        check(value > 66*scale, 'insufficient leaf bound')
        leaves.append(value)
    node(tree)
    print(f'All {len(leaves)} leaves verified. Minimum numerator {min(leaves)}.')
    # The covering problem itself cannot give a stronger lower bound on rank.
    normal = [3,4,5,9,10,11,14,14,15,16,17,18,19,24,25,28,30,31,37,38,
              39,42,43,45,46,48,51,52,55,58,60,61,63,65,66,68,71,74,75,78,
              80,81,83,84,87,88,89,95,96,98,101,102,107,108,109,110,111,112,
              115,116,117,121,122,123,126]
    use = normal + [254+103,254+212]
    load = [0]*341
    for j in use:
        for i,v in cols[j][2]:
            load[i] += v
    check(sum(cols[j][0] for j in use) == 67 and min(load) >= 4, 'primal cover')
    check(all(use.count(j) <= hi[j] for j in use), 'capacities')
    print('Minimum cover cost 67. Stabilizer rank at least 67. General upper bound 60.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', required=True, type=Path)
    folder = parser.parse_args().check
    for t in range(4, 66, 2):
        test_family(t)
    print('All 31 cubic instances through 640 sites verified.')
    for b in range(3, 7):
        test_regular(b, 2**(b-1)+1)
    print('Sharp regular rates and logical triples checked at degrees 3 through 6.')
    for n in range(5, 65):
        cycle = {(i,i+1) for i in range(n-1)} | {(0,n-1)}
        p = n//5
        p -= (n-p) % 2
        unmatched = {5*j for j in range(p)}
        active = sorted(set(range(n)) - unmatched)
        matching = set(zip(active[::2], active[1::2]))
        verify_matching(range(n), cycle, matching, 2*n, (n+p)//2)
    print('Boundary rule and optimal constructions verified on 60 cycles.')
    instance = graph(folder)
    lower(folder, instance, 49)
    lower(folder, instance, 50)
    matching_bound(instance)
    upper(folder, instance)
