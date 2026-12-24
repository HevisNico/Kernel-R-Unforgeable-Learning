"""Static placements and noisy memory checks. Requires Python 3.10+.

Coordinates are (column, row), starting at zero. The first s*s sites are
row-major. The file is independent of the other verification programs.
"""
import argparse
import csv
import io
import itertools as it
import math
from collections import Counter, defaultdict, deque
from decimal import Decimal, localcontext
from pathlib import Path


def layout(s, heavy):
    """Return adjacency lists and a physical path per oriented grid edge."""
    assert s >= 3 and s % 2 == 1
    n = (5*s*s-2*s-1)//2 if heavy else s*s
    adj = [set() for _ in range(n)]
    paths = {}

    def edge(a, b):
        adj[a].add(b)
        adj[b].add(a)

    def put(path):
        a, b = path[0], path[-1]
        paths[a, b] = path
        paths[b, a] = path[::-1]
        for x, y in it.pairwise(path):
            edge(x, y)

    def flag(x, y):
        return s*s + (s*s-1)//2 + y*(s-1)+x

    for y in range(s):
        for x in range(s-1):
            a = y*s+x
            put((a, flag(x, y), a+1) if heavy else (a, a+1))
    for y in range(s-1):
        for x in range(s):
            a = y*s+x
            j = x if x % 2 == y % 2 else x+1
            q = s*s+y*((s+1)//2)+j//2
            if not heavy:
                put((a, a+s))
            elif j in (0, s):
                put((a, q, a+s))
            else:
                put((a, flag(j-1, y), q, flag(j-1, y+1), a+s))
    if heavy:
        assert sum(map(len, adj)) == 2*(2*s*(s-1)+s*s-1)
        assert max(map(len, adj)) <= 3
        assert all(not (adj[u] & adj[v]) for u in range(n) for v in adj[u])
        assert all(len(adj[u] & adj[v]) <= 1 for u, v in it.combinations(range(n), 2))
        if s == 3:
            assert {(u, v) for u in range(n) for v in adj[u] if u < v} == {
                (0,13),(1,13),(1,14),(2,14),(3,15),(4,15),(4,16),(5,16),
                (6,17),(7,17),(7,18),(8,18),(0,9),(3,9),(5,12),(8,12),
                (10,14),(10,16),(11,15),(11,17)}
    return adj, paths


def brisbane():
    """Undirected graph from Qiskit's archived ibm_brisbane 1.1.79 snapshot."""
    adj = [set() for _ in range(127)]

    def edge(a, b):
        adj[a].add(b)
        adj[b].add(a)

    start = [0, 18, 37, 56, 75, 94, 112]
    for y in range(7):
        for x in range(int(y == 6), 13 if y == 0 else 14):
            edge(start[y]+x, start[y]+x+1)
    for y in range(6):
        for j in range(4):
            x = 4*j + 2*(y % 2)
            aux = 14+19*y+j
            for r in (y, y+1):
                edge(aux, start[r]+x)
    assert sum(map(len, adj)) == 288 and max(map(len, adj)) == 3
    assert all(not (adj[u] & adj[v]) for u in range(127) for v in adj[u])
    assert all(len(adj[u] & adj[v]) <= 1 for u, v in it.combinations(range(127), 2))
    # Reindex a 5 by 5 grid first. All paths use the original edges only.
    labels = [start[y]+x for y in range(1, 6) for x in range(1, 10, 2)]
    labels += sorted(set(range(127))-set(labels))
    number = {v: i for i, v in enumerate(labels)}
    graph = [{number[v] for v in adj[u]} for u in labels]
    paths = {}
    for a in range(25):
        r, c = divmod(a, 5)
        if c < 4:
            paths[a, a+1] = (a, number[labels[a]+1], a+1)
        if r < 4:
            y, x = r+1, 2*c+1
            near, = (u for u in (x-1, x+1) if u % 4 == 2*(y % 2))
            paths[a, a+5] = (a, number[start[y]+near], number[14+19*y+near//4],
                              number[start[y+1]+near], a+5)
    for (a, b), route in list(paths.items()):
        paths[b, a] = route[::-1]
    return adj, graph, paths, labels


def brisbane_blocks(adj):
    # A feasibility certificate. No optimization package is needed to check it.
    blocks = [
        (2,0,1,2,3,4), (7,5,6,7,8,9), (11,10,11,12,13,17),
        (19,14,18,19,21,33), (23,15,22,23,24,25), (27,16,26,27,28,29),
        (32,30,31,32,36,51), (39,20,37,38,39,40), (44,34,42,43,44,45),
        (48,35,47,48,49,50), (54,46,54,63,64,65), (60,41,53,60,61,62),
        (67,55,66,67,68,69), (71,57,58,59,71,78), (75,75,76,77,90,94),
        (82,72,80,81,82,83), (86,73,84,85,86,93), (89,70,74,87,88,89),
        (98,79,91,98,99,100), (101,92,101,102,103,110),
        (105,104,105,106,107,111), (109,95,96,97,109,113),
        (116,114,115,116,117,118), (121,119,120,121,122,123),
        (126,108,112,124,125,126)]
    balls = [{u}.union(ns, *(adj[v] for v in ns)) for u, ns in enumerate(adj)]
    assert max(map(len, balls)) == 7
    assert all(set(block) <= balls[u] for u, *block in blocks)
    assert len({q for center, *block in blocks for q in block}) == 125
    return blocks


def pack(adj):
    """Greedy disjoint five-site supports inside two-balls, in center order."""
    used = set()
    for v, nbr in enumerate(adj):
        ball = {v}.union(nbr, *(adj[x] for x in nbr))
        if len(ball-used) >= 5:
            block = sorted(ball-used)[:5]
            used.update(block)
            yield v, block


def assign(adj, radius, centers, size):
    """Match copies of prescribed centers to distinct sites within radius."""
    balls = []
    for v in centers:
        sites = {v}
        for _ in range(radius):
            sites = sites.union(*(adj[q] for q in sites))
        balls.append(sorted(sites))
    owner = {}

    def add(i, marked):
        for v in balls[i]:
            if v not in marked:
                marked.add(v)
                if v not in owner or add(owner[v], marked):
                    owner[v] = i
                    return True
        return False

    for j in range(len(centers)):
        for _ in range(size):
            assert add(j, set())
    result = []
    for j, v in enumerate(centers):
        group = sorted(q for q in owner if owner[q] == j)
        assert len(group) == size and set(group) <= set(balls[j])
        result.append([radius, size, v, ' '.join(map(str, group))])
    return result


def css_blocks():
    """Verify the Hamming and double-error-correcting CSS matrices."""
    def mul(a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a & 32:
                a ^= 0b100101
        return result

    for size, k, d in ((15,7,3), (31,21,3), (31,11,5), (32,10,6)):
        h = list(range(1, size+1))
        if d > 3:
            h = [a + (mul(a, mul(a,a)) << 5) for a in range(1,32)]
        if d == 6:
            h = [v+1024 for v in [0]+h]
        rows = [mask(i for i, v in enumerate(h) if (v >> j) & 1)
                for j in range((size-k)//2)]
        assert rank(rows) == len(rows)
        assert all((u & v).bit_count() % 2 == 0 for u in rows for v in rows)
        # Below d no subset can sum to zero. At d find a non-row-space word.
        for weight in range(1, d+1):
            for subset in it.combinations(range(size), weight):
                syndrome = 0
                for i in subset:
                    syndrome ^= h[i]
                if not syndrome:
                    assert weight == d
                    if rank(rows+[mask(subset)]) > len(rows):
                        break
            else:
                assert weight < d


def rank(rows):
    pivots = {}
    for value in rows:
        while value:
            i = value.bit_length()-1
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    return len(pivots)


def mask(sites):
    return sum(1 << v for v in sites)


def patch(d):
    """Checks in cyclic order, representatives on the top row and left column."""
    s = 2*d-1
    typ, checks, data = {}, {}, set()
    for v in range(s*s):
        y, x = divmod(v, s)
        if (x+y) % 2 == 0:
            data.add(v)
            continue
        typ[v] = 'X' if x % 2 else 'Z'
        checks[v] = tuple(b*s+a if 0 <= a < s and 0 <= b < s else None
                          for a, b in ((x,y-1), (x+1,y), (x,y+1), (x-1,y)))
    hz = {v: mask(q for q in ns if q is not None) for v, ns in checks.items()}
    for t in 'XZ':
        assert rank(hz[v] for v in checks if typ[v] == t) == d*(d-1)
    assert all((hz[a] & hz[b]).bit_count() % 2 == 0 for a in checks
               for b in checks if typ[a] != typ[b])
    lz = set(range(0, s, 2))
    lx = set(range(0, s*s, 2*s))
    assert len(lz & lx) == 1
    for v in checks:
        assert (hz[v] & mask(lz if typ[v] == 'X' else lx)).bit_count() % 2 == 0
    return data, checks, typ, lz, lx


def layers(s, adj, paths, data, checks, typ):
    """One clock per list. Include idles on all live wires, discard spent relays."""
    out = []

    def step(gates, live):
        wires = [v for op, *qs in gates for v in qs]
        assert len(wires) == len(set(wires)) and set(wires) <= live
        for op, *qs in gates:
            if op == 'CX':
                assert qs[1] in adj[qs[0]]
        out.append(gates + [('I', q) for q in sorted(live-set(wires))])

    for t in 'XZ':
        anc = [v for v in checks if typ[v] == t]
        live = data.union(anc)
        step([('P'+t, v) for v in anc], live)
        for j in range(4):
            routes = []
            for v in anc:
                q = checks[v][j]
                if q is not None:
                    routes.append(paths[v, q] if t == 'X' else paths[q, v])
            assert len(set(it.chain(*routes))) == sum(map(len, routes))
            aux = {q for p in routes for q in p[1:-1]}
            assert all(q >= s*s for q in aux)
            if aux:
                step([('PZ', q) for q in sorted(aux)], live | aux)
            sequences = []
            for path in routes:
                gates = [('CX', u, v) for u, v in it.pairwise(path)]
                sequences.append((path, gates + gates[-2::-1]))
            for k in range(max(len(g) for _, g in sequences)):
                batch = [(p, g[k]) for p, g in sequences if k < len(g)]
                step([gate for _, gate in batch],
                     live.union(*(p[1:-1] for p, _ in batch)))
        step([('M'+t, v) for v in anc], live)
    return out


def faults(adj, model, cycle, rounds):
    """Back-propagate sensitivities of reports and two final logical parities.

    Each signature is a pair of integers. In each sector bit zero is the
    logical parity and higher bits are syndrome differences, check-major
    within a time slice. A list per location retains all Pauli multiplicities.
    """
    data, checks, typ, lz, lx = model
    m = len(checks)//2
    idx = {v: k for t in 'XZ' for k, v in
           enumerate(v for v in checks if typ[v] == t)}

    def report(v, t):
        b = 1 << (1+t*m+idx[v])
        return b ^ (b << m) if t < rounds else b

    x, z = [0]*len(adj), [0]*len(adj)
    for v in checks:
        for q in checks[v]:
            if q is not None:
                (z if typ[v] == 'X' else x)[q] ^= report(v, rounds)
    for q in lz:
        x[q] ^= 1
    for q in lx:
        z[q] ^= 1
    for t in reversed(range(rounds)):
        for layer in reversed(cycle):
            for op, a, *args in reversed(layer):
                if op == 'CX':
                    b, = args
                    xx = (0, x[a], x[b], x[a] ^ x[b])
                    zz = (0, z[a], z[b], z[a] ^ z[b])
                    yield list(it.product(xx, zz))[1:]
                    x[a] ^= x[b]
                    z[b] ^= z[a]
                elif op == 'I':
                    yield [(x[a], 0), (0, z[a]), (x[a], z[a])]
                elif op.startswith('M'):
                    x[a] = report(a, t) if op == 'MZ' else 0
                    z[a] = report(a, t) if op == 'MX' else 0
                    yield [(x[a], z[a])]
                else:
                    assert op in ('PX', 'PZ')
                    yield [(x[a], 0) if op == 'PZ' else (0, z[a])]
                    x[a] = z[a] = 0


def signatures(locations):
    """Check sector graphs, single-fault recovery and shortest logical walks."""
    all_edges = []
    for j in (0, 1):
        edges = {f[j] for loc in locations for f in loc} - {0}
        assert all(1 <= (f >> 1).bit_count() <= 2 for f in edges)
        assert len({f >> 1 for f in edges}) == len(edges)
        all_edges.append(edges)
    return all_edges


def circuit_distance(edges):
    """Shortest odd-label cycle, joining the free boundary to a single vertex."""
    adj = defaultdict(list)
    for f in sorted(edges):
        bits = [i for i in range(1, f.bit_length()) if (f >> i) & 1]
        a, b = (bits+[0])[:2]
        adj[a].append((b, f & 1))
        adj[b].append((a, f & 1))
    best = math.inf
    for start in {a for a in adj if any(t for _, t in adj[a])}:
        dist = {(start, 0): 0}
        queue = deque(dist)
        while queue:
            u, p = queue.popleft()
            if dist[u, p]+1 >= best:
                continue
            for v, flip in adj[u]:
                w = (v, p ^ flip)
                if w not in dist:
                    dist[w] = dist[u, p]+1
                    if w == (start, 1):
                        best = dist[w]
                        break
                    queue.append(w)
    return best, max(len(adj[a]) for a in adj if a)


def lookup(edges):
    """Minimum edge count through weight two, ties to logical bit zero."""
    answer = {0: 0}
    for e in edges:
        answer[e >> 1] = e & 1
    for a, b in it.combinations(sorted(edges), 2):
        f = a ^ b
        if f not in edges and (f ^ 1) not in edges:
            answer[f >> 1] = min(answer.get(f >> 1, 1), f & 1)
    return answer


def second_order(locations, sectors):
    """Joint X or Z failure. Each active location has 15 equiprobable tickets."""
    dx, dz = map(lookup, sectors)

    def fails(a, b):
        x, z = a[0] ^ b[0], a[1] ^ b[1]
        return dx[x >> 1] != x & 1 or dz[z >> 1] != z & 1

    total = Counter()
    same = 0
    for loc in locations:
        w = 15//len(loc)
        for a in loc:
            assert not fails(a, (0, 0))
            total[a] += w
        same += w*w*sum(fails(a, b) for a, b in it.combinations(loc, 2))
    bad = sum(na*nb for (a, na), (b, nb) in it.combinations(total.items(), 2)
              if fails(a, b)) - same
    assert 0 < bad <= 225*math.comb(len(locations), 2)
    return bad


def interval(n, bad, prob):
    with localcontext() as ctx:
        ctx.prec = 60
        p = Decimal(prob)
        q = 1-p
        low = Decimal(bad)/225*p*p*q**(n-2)
        tail = 1-q**n-n*p*q**(n-1)-math.comb(n, 2)*p*p*q**(n-2)
        return f'{low:.11E}', f'{low+tail:.11E}'


def audit_forward(adj, model, cycle, rounds, locations):
    """Simulate all one-fault trajectories in parallel as bit columns.

    This independent forward calculation first stores unprocessed reports.
    It compares the histogram, so no agreement in fault ordering is needed.
    """
    data, checks, typ, lz, lx = model
    x, z = [0]*len(adj), [0]*len(adj)
    reports = {v: [] for v in checks}
    offset = 0

    def inject(q, paulis):
        nonlocal offset
        for i, pauli in enumerate(paulis, start=1):
            if pauli & 1:
                x[q] ^= 1 << (offset+i-1)
            if pauli & 2:
                z[q] ^= 1 << (offset+i-1)

    for _ in range(rounds):
        for layer in cycle:
            for op, a, *args in layer:
                if op == 'CX':
                    b, = args
                    x[b] ^= x[a]
                    z[a] ^= z[b]
                    inject(a, range(1, 16))
                    inject(b, (i >> 2 for i in range(1, 16)))
                    offset += 15
                elif op == 'I':
                    inject(a, [1, 2, 3])
                    offset += 3
                elif op.startswith('P'):
                    x[a] = z[a] = 0
                    inject(a, [1 if op == 'PZ' else 2])
                    offset += 1
                else:
                    value = x[a] if op == 'MZ' else z[a]
                    reports[a].append(value ^ (1 << offset))
                    offset += 1
    assert offset == sum(map(len, locations))
    decoded = []
    for field, measured, logical in [(x, 'Z', lz), (z, 'X', lx)]:
        raw = [0]*offset
        for q in logical:
            for i in range(offset):
                raw[i] ^= (field[q] >> i) & 1
        sites = [v for v in checks if typ[v] == measured]
        for j, v in enumerate(sites):
            final = 0
            for q in checks[v]:
                if q is not None:
                    final ^= field[q]
            previous = 0
            for t, value in enumerate(reports[v]+[final]):
                diff = previous ^ value
                while diff:
                    bit = diff & -diff
                    raw[bit.bit_length()-1] |= 1 << (1+t*len(sites)+j)
                    diff ^= bit
                previous = value
        decoded.append(raw)
    assert Counter(zip(*decoded)) == Counter(it.chain(*locations))


def audit_pairs(locations, sectors, expected):
    """Accumulate pairs one group of identical locations at a time."""
    decisions = []
    for edges in sectors:
        table = {}
        for a in [0]+sorted(edges):
            for b in [0]+sorted(edges):
                code = a ^ b
                score = (int(a != 0)+int(b != 0), code & 1)
                syndrome = code >> 1
                table[syndrome] = min(score, table.get(syndrome, (3, 0)))
        decisions.append({(k << 1) | s[1] for k, s in table.items()})
    good_x, good_z = decisions
    groups = Counter(tuple(sorted(loc*(15//len(loc)))) for loc in locations)
    history = Counter()
    bad = 0
    for group, n in groups.items():
        here = Counter(group)
        for (x, z), m in here.items():
            bad += n*m*sum(k for (a, b), k in history.items()
                           if (x ^ a) not in good_x or (z ^ b) not in good_z)
            bad += math.comb(n, 2)*m*sum(k for (a, b), k in here.items()
                                         if (x ^ a) not in good_x or (z ^ b) not in good_z)
        history.update({q: n*m for q, m in here.items()})
    assert bad == expected


def tables():
    circuits = [['host','d','sites','data','checks','rounds','cx_layers','ticks',
                 'cx','prep','readout','idle','locations','pauli_cases','edges_x',
                 'edges_z','max_degree','distance_x','distance_z']]
    pairs = [['host','d','rounds','locations','bad_tickets','pair_tickets',
              'p','two_fault_term','term_plus_tail']]
    placements = [['side','sites','center','q0','q1','q2','q3','q4']]
    schedule = [['host','d','tick','op','first','second']]
    for s in (3,5,7,9,11,13):
        adj, _ = layout(s, True)
        for center, block in pack(adj):
            placements.append([s, len(adj), center, *block])
    original, chip, routes, hardware_ids = brisbane()
    chip_edges = [['u','v']] + [[u,v] for u, ns in enumerate(original)
                                for v in sorted(ns) if u < v]
    for block in brisbane_blocks(original):
        placements.append(['Brisbane',127,*block])
    css_blocks()
    blocks = [['radius','size','center','sites']]
    blocks += assign(original, 4, [4,29,40,67,79,106,110], 15)
    blocks += assign(original, 6, [28,33,93,98], 31)
    blocks += assign(original, 6, [16,59,101], 32)
    by_distance = {}
    for d, heavy in [*it.product((3, 5, 7), (False, True)), (3, 'chip')]:
        host = 'heavy-hex' if heavy else 'square'
        s = 2*d-1
        if heavy == 'chip':
            host = 'Brisbane'
            adj, paths, labels = chip, routes, hardware_ids
        else:
            adj, paths = layout(s, heavy)
            labels = list(range(len(adj)))
        model = patch(d)
        data, checks, typ, _, _ = model
        cycle = layers(s, adj, paths, data, checks, typ)
        counts = Counter(op for layer in cycle for op, *_ in layer)
        depth = sum(any(g[0] == 'CX' for g in layer) for layer in cycle)
        assert (depth, len(cycle)) == ((40, 52) if heavy else (8, 12))
        if d == 3:
            for tick, layer in enumerate(cycle):
                for op, a, *b in layer:
                    schedule.append([host, d, tick, op, labels[a], labels[b[0]] if b else ''])
        loc = list(faults(adj, model, cycle, d))
        edges = signatures(loc)
        assert edges == by_distance.setdefault(d, edges)
        (dx, mx), (dz, mz) = map(circuit_distance, edges)
        assert dx == dz == d
        circuits.append([host, d, len(adj), len(data), len(checks), d, depth,
                         len(cycle), counts['CX'], counts['PZ']+counts['PX'],
                         counts['MZ']+counts['MX'], counts['I'], len(loc),
                         sum(map(len, loc)), *map(len, edges), max(mx, mz), dx, dz])
        if d == 3:
            audit_forward(adj, model, cycle, d, loc)
            bad = second_order(loc, edges)
            audit_pairs(loc, edges, bad)
            for prob in ('1e-6','1e-5','1e-4','1e-3'):
                pairs.append([host,d,d,len(loc),bad,225*math.comb(len(loc), 2),
                              prob,*interval(len(loc), bad, prob)])
    return {'blocks.csv': blocks, 'brisbane.csv': chip_edges, 'placements.csv': placements, 'circuits.csv': circuits,
            'pairs.csv': pairs, 'schedule.csv': schedule}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--check', type=Path)
    mode.add_argument('--write', type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    for filename, rows in tables().items():
        out = io.StringIO()
        csv.writer(out, lineterminator='\n').writerows(rows)
        raw = out.getvalue().encode('ascii')
        path = (args.check or args.write)/filename
        if args.write:
            path.write_bytes(raw)
        else:
            assert raw == path.read_bytes(), filename
        print(filename, len(rows)-1, 'rows')
