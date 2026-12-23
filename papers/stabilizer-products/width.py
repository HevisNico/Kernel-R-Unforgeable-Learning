"""Exact path-decomposition version of the bounded-width design algorithm.

The graph is a sequence of adjacency bitmasks, as in cut_test.py. Label the
vertices in sweep order. The running time depends very strongly on how many
sites lie between the endpoints of the widest allowed ball in this order.
"""
import argparse
import csv
import io
from functools import lru_cache
from itertools import combinations
from pathlib import Path


def bits(x):
    while x:
        a = x & -x
        yield a.bit_length()-1
        x ^= a


def parity(g, p):
    # Local digits are I, X, Z, Y in that order. XOR symplectic products.
    a = 0
    while g and p:
        a ^= (g & (p >> 1)) ^ ((g >> 1) & p)
        g >>= 2
        p >>= 2
    return a & 1


def pair_digit(t):
    return t & 3, t >> 2


def expansion(base):
    # Insert a new least significant site with an unrestricted Pauli label.
    return tuple(sum(((1 << base)-1) << (j*base) for j in bits(x))
                 .to_bytes(base, 'little') for x in range(256))


SPREAD = {b: expansion(b) for b in (4, 16)}


def grow(mask, base):
    raw = mask.to_bytes((mask.bit_length()+7)//8, 'little')
    return int.from_bytes(b''.join(map(SPREAD[base].__getitem__, raw)), 'little')


@lru_cache(maxsize=256)
def constraints(w, balls, css):
    # Pauli rank predicates on a future row and a pair of test Paulis.
    out = []
    if not balls:
        return ()
    for g in range(1, 4**w):
        support = 0
        kinds = 0
        for j in range(w):
            p = (g >> (2*j)) & 3
            if p:
                kinds |= p
                support |= 1 << (w-j-1)
        if (css and kinds == 3) or not any(support & ~b == 0 for b in balls):
            continue
        compatible = sum(1 << x for x in range(4**w) if not parity(g, x))
        # A check commutes globally when the local signs cancel. Compute
        # two separate XOR masks, one per test operator.
        universe = (1 << (16**w))-1
        mask = universe
        for slot in (0, 1):
            anti = 0
            for j in range(w):
                h = (g >> (2*j)) & 3
                if h:
                    step_size = 16**j
                    cell = (1 << step_size)-1
                    local = sum(cell << (step_size*t) for t in range(16)
                                if parity(h, pair_digit(t)[slot]))
                    anti ^= local * (universe // ((1 << (16*step_size))-1))
            mask &= ~anti
        out.append((g, compatible, mask))
    return out


def forget(state, w, d):
    future, table = state
    # The first site is most significant. A future row must be zero there.
    future &= (1 << (4**(w-1)))-1
    stride = 16**(w-1)
    low = (1 << stride)-1
    new = [0]*(2*d)
    for t in range(16):
        p, q = pair_digit(t)
        extra = 2*int(p != 0)
        flip = parity(p, q)
        for k in range(2*d-extra):
            new[(k+extra) ^ flip] |= (table[k] >> (stride*t)) & low
    # A bad pair entirely in the past cannot be excluded by a new row.
    if any(m & 1 for m in new[1::2]):
        return None
    # Retain exactly the minimum forgotten weight for each pair and sign.
    seen = [0, 0]
    for k in range(2*d):
        new[k] &= ~seen[k % 2]
        seen[k % 2] |= new[k]
    return future, tuple(new)


def keep(states, state, value):
    if state is not None and (state not in states or value < states[state]):
        states[state] = value


def step(states, w, add, balls, d, css):
    for _ in range(add):
        states = {(grow(f, 4), tuple(grow(x, 16) for x in table)): m
                  for (f, table), m in states.items()}
    for g, compatible, mask in constraints(w, balls, css):
        bit = 1 << g
        # Freeze the old costs before considering the include branch.
        for (future, table), cost in list(states.items()):
            if future & bit:
                target = (future & compatible, tuple(x & mask for x in table))
                keep(states, target, cost+1)
    result = {}
    for state, cost in states.items():
        keep(result, forget(state, w, d), cost)
    return result


def sweep(graph, r, d, css=False, width_limit=3):
    """Return (optimal k, window size, max surviving states, distinct sweeps).

    Each support is processed when its first vertex leaves. Values of
    width_limit above three may require a very large amount of memory.
    """
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    assert r >= 1 and d >= 1 and graph
    n = len(graph)
    for i, adj in enumerate(graph):
        assert 0 <= adj < 1 << n and not (adj & (1 << i))
        assert all(graph[j] & (1 << i) for j in bits(adj))
    windows = [[] for _ in graph]
    balls = set()
    for i in range(n):
        sites = 1 << i
        for _ in range(r):
            new = sites
            for j in bits(sites):
                new |= graph[j]
            sites = new
        balls.add(sites)
    for ball in sorted(balls):
        i = next(bits(ball))
        windows[i].append(ball >> i)
    width = max(v.bit_length() for row in windows for v in row)
    if d == 1 or d > width:
        return (n if d == 1 else 0), width, 0, 0
    if width > width_limit:
        raise ValueError(f'ordered width {width} exceeds {width_limit}')
    states = {(1, (1,)+(0,)*(2*d-1)): 0}
    peak, right = 0, 0
    cache = {}
    for i, row in enumerate(windows):
        stop = max([right]+[i+v.bit_length() for v in row])
        w = stop-i
        assert w >= 1
        shift = min(states.values())
        profile = frozenset((state, value-shift) for state, value in states.items())
        key = (w, stop-right, tuple(row), profile)
        if key not in cache:
            cache[key] = step(dict(profile), w, stop-right, tuple(row), d, css)
        states = {s: v+shift for s, v in cache[key].items()}
        peak = max(peak, len(states))
        right = stop
    return n-min(states.values()), width, peak, len(cache)


def graph(n, edges):
    adj = [0]*n
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return tuple(adj)


def verify(directory):
    # Independent reference optima from cut_test.py and direct enumeration.
    rows = [['graph','n','edge_mask','r','d','class','k','width',
             'peak_after_forget','transfer_cache_entries']]

    def run(label, g, d, css, expected, limit, code=''):
        result = sweep(g, 1, d, css, limit)
        assert result[0] == expected, (label, len(g), code, d, css, result)
        rows.append([label,len(g),code,1,d,'CSS' if css else 'stabilizer',*result])

    with (directory/'hosts.csv').open(encoding='ascii') as handle:
        for record in list(csv.reader(handle))[1:]:
            n, label, _, d, k, kc = map(int, record)
            edges = list(combinations(range(n), 2))
            g = graph(n, [edges[j] for j in bits(label)])
            # Exercise all labeled instances with a width at most three in
            # this order, without relying on the cut optimizer at runtime.
            if any((ns | (1 << i)).bit_length()-next(bits(ns | (1 << i))) > 3
                   for i, ns in enumerate(g)):
                continue
            for css, expected in ((False, k), (True, kc)):
                run('small', g, d, css, expected, 3, label)
    for n in (1000,):
        g = graph(n, [(i,i+1) for i in range(n-1)])
        for d in (2,3):
            for css in (False, True):
                run('path', g, d, css, 0, 3)
    # A connected chain of stars joined at successive leaves. Its optimum
    # at distance two also follows from the weighted incidence bound.
    blocks = 100
    edges = [(4*i+1, 4*i+j) for i in range(blocks) for j in (0,2,3)]
    edges += [(4*i-1,4*i) for i in range(1,blocks)]
    run('linked_stars', graph(4*blocks, edges), 2, True, 2*blocks, 4)
    output = io.StringIO()
    csv.writer(output, lineterminator='\n').writerows(rows)
    return output.getvalue().encode('ascii')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--check', type=Path)
    mode.add_argument('--write', type=Path)
    args = parser.parse_args()
    directory = args.check or args.write
    result = verify(directory)
    dest = directory/'width.csv'
    if args.check:
        assert dest.read_bytes() == result
    else:
        dest.write_bytes(result)
    print(dest.name, result.count(b'\n')-1, 'rows')
