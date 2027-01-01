#!/usr/bin/env python3
"""Check the two projections on the same cubic graph for D = K4 and K3,3.

Run with Python 3.10+ and the standard library:
    python3 -B projections.py

Vertices are numbered from 1. Odd positions lie on the left. The two
projections have the same variable coordinates in an endpoint encoding:
at each endpoint we list the allowed symbols in F_2 and F_3 by indicator
bits. A free edge still carries a *shared* symbol. Split endpoints are
independent. Weight counts below refer only to these indicator bits.

We check the block minors, the thin order, and all input coefficients
by row reduction, without enumerating the input cube. This test does not
build a physical host, count its ports or measure tensor proof cost.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def edge(u, v):
    """Orient an edge from its odd endpoint to its even endpoint."""
    check((u - v) % 2, "same-color endpoints")
    return (u, v) if u % 2 else (v, u)


def block(v):
    return (v - 1) // 18


def build(m, base):
    """Use one adjacent pair of slots per base incidence."""
    check(len(set(base)) == len(base) and all(0 <= u < v < m for u, v in base),
          "base graph must be simple")
    slots = {}
    for u in range(m):
        neighbors = sorted(v if u == w else w for w, v in base if u in (w, v))
        check(len(neighbors) == 3, "base graph must be cubic")
        for i, v in enumerate(neighbors):
            slots[u, v] = (18*u + 2*i + 1, 18*u + 2*i + 2)
    cross = []
    for u, v in base:
        a, b = slots[u, v]
        c, d = slots[v, u]
        cross.extend((edge(a, d), edge(c, b)))

    n = 18*m
    cycle = {edge(i, i % n + 1) for i in range(1, n+1)}
    local = {edge(18*u + j, 18*u + j + 3) for u in range(m) for j in (7, 8, 9)}
    data = {edge(18*u + j, 18*u + j + 3) for u in range(m) for j in (13, 14, 15)}
    cross = set(cross)
    check(len(cycle) == n and len(local) == len(data) == len(cross) == 3*m,
          "class sizes")
    matching = cross | local | data
    vertices = set(range(1, n+1))
    check(Counter(v for e in matching for v in e) == Counter(vertices),
          "chords must form a perfect matching")
    check(not matching & cycle, "a chord coincides with a cycle edge")
    host = cycle | matching
    check(len(host) == 27*m and all(u % 2 == 1 and v % 2 == 0 for u, v in host),
          "bad edge counts or orientation")
    check(all(sum(v in e for e in host) == 3 for v in vertices), "degrees")
    return host, cycle, cross, local, data


def block_minor(core, m):
    """Contract the 18-position paths, dropping loops but keeping multiplicity."""
    for u in range(m):
        check(all(edge(18*u+j, 18*u+j+1) in core for j in range(1, 18)),
              "a block is missing a path edge")
    return Counter(tuple(sorted((block(u), block(v)))) for u, v in core
                   if block(u) != block(v))


def expansion(m, base):
    """Exact edge expansion on the small base graph only."""
    return min(Fraction(sum((u in s) != (v in s) for u, v in base), size)
               for size in range(1, m//2+1) for s in combinations(range(m), size))


def bag_bound(n, core):
    """Verify interval bags for the line graph in the cyclic vertex order."""
    largest = 0
    before = set()
    for i in range(1, n+1):
        after = {e for e in core if (e[0] <= i) != (e[1] <= i)}
        bag = {e for e in core if min(e) <= i <= max(e)}
        check(bag == before | after, "a bag differs from the adjacent cut union")
        check({e for e in core if i in e} <= bag, "missing incident clique")
        largest = max(largest, len(bag))
        before = after
    return largest


def endpoint_bits(host, split, data):
    """Literal table indexed by edge, endpoint, branch and allowed value.

    The tuple (p, j, s) denotes the literal [input bit j in branch p = s].
    For the ternary branch, a binary input never displays symbol 2.
    """
    index = {e: i for i, e in enumerate(sorted(data))}
    table = {}
    for e in host:
        for endpoint in e:
            for p in (2, 3):
                for s in range(p):
                    if e not in split:
                        value = 1
                    elif e in data and endpoint == e[0] and s < 2:
                        value = (p, index[e], s)
                    else:
                        value = int(s == 0)
                    table[e, endpoint, p, s] = value
    return table


def indicators(table, t):
    literal = {key: value for key, value in table.items() if isinstance(value, tuple)}
    expected = Counter((p, i, s) for p in (2, 3) for i in range(t) for s in (0, 1))
    check(Counter(literal.values()) == expected, "literal multiplicities")
    # Each complementary pair contributes exactly one at every input.
    return literal, sum(value == 1 for value in table.values()) + 2*t


def obstruction(n, core, data, p):
    """Eliminate only the shared edge columns, keeping the symbolic RHS.

    The remaining columns encode a constant and all coefficients of the
    input bits. A row with zero left side is a compatibility condition.
    """
    shared = sorted(core)
    size = len(shared)
    rows = [[0]*(size + 1 + len(data)) for _ in range(n)]
    for j, (u, v) in enumerate(shared):
        rows[u-1][j] = rows[v-1][j] = 1
    # Position 13 of the first block is the common exceptional left vertex.
    rows[13-1][size] = 1
    for j, (u, _) in enumerate(sorted(data)):
        rows[u-1][size+1+j] = p-1
    rank = 0
    for j in range(size):
        pivot = next((i for i in range(rank, n) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        pivot_row = rows[rank]
        for i in range(rank+1, n):
            if rows[i][j]:
                c = rows[i][j] * pow(pivot_row[j], -1, p) % p
                rows[i] = [(x-c*y) % p for x, y in zip(rows[i], pivot_row, strict=True)]
        rank += 1
    check(rank == n-1 and not any(rows[-1][:size]), "unexpected shared-edge rank")
    condition = rows[-1][size:]
    check(condition[0], "zero constant in the compatibility row")
    inv = pow(condition[0], -1, p)
    return tuple(x*inv % p for x in condition)


def example(name, m, base):
    host, cycle, cross, local, data = build(m, base)
    n, t = 18*m, len(data)
    h = expansion(m, base)
    check(h > 0, "disconnected base")
    wide, thin = host - (data | local), host - (data | cross)
    check(wide == cycle | cross and thin == cycle | local, "wrong retained chords")
    quotient_cycle = Counter(tuple(sorted((i, (i+1) % m))) for i in range(m))
    check(block_minor(wide, m) == quotient_cycle + Counter(base) + Counter(base),
          "expected two copies of each base edge and the block cycle")
    check(block_minor(thin, m) == quotient_cycle, "unexpected inter-block chords")
    peak = bag_bound(n, thin)
    check(peak <= 6, "thin order exceeds six")

    first = endpoint_bits(host, data | local, data)
    second = endpoint_bits(host, data | cross, data)
    check(first.keys() == second.keys(), "different coordinate sets")
    literal, weight = indicators(first, t)
    check(indicators(second, t) == (literal, weight), "different literals or weights")
    check(weight == 234*m and len(first) == 270*m, "indicator counts")
    changes = sum(first[i] != second[i] for i in first)
    check(changes == 36*m, "number of changed constant coordinates")

    for p in (2, 3):
        for core in (wide, thin):
            row = obstruction(n, core, data, p)
            check(row == (1,) + (p-1,)*t, "expected 1 minus the input sum")
    # Each branch now depends only on the Hamming weight of its block.
    refusals = sum(comb(t, j)*comb(t, k) for j in range(t+1) for k in range(t+1)
                   if j % 2 != 1 and k % 3 != 1)
    check(0 < refusals < 2**(2*t), "constant predicate")
    print(f"{name}: h(D)={h}, |V(B)|={n}, |E(B)|={len(host)}, "
          f"{len(wide)} shared edges per core, {2*t} input bits.")
    print(f"  Wide quotient 2D + cycle, thin quotient cycle, largest thin bag {peak}.")
    print(f"  Endpoint weight {weight}/{len(first)}, {len(literal)} identical variable "
          f"coordinates, {changes} changed constants.")
    print(f"  Both predicates: sum(x)=1 mod 2 OR sum(y)=1 mod 3. "
          f"Rejected inputs {refusals}/{2**(2*t)}.")


def main():
    example("K4", 4, tuple(combinations(range(4), 2)))
    example("K3,3", 6, tuple((u, v) for u in range(3) for v in range(3, 6)))
    print("Graph and endpoint checks only. Physical ports and tensor costs are not tested.")


if __name__ == "__main__":
    main()
