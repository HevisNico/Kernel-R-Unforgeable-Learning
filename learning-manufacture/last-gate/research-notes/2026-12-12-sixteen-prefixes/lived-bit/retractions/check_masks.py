#!/usr/bin/env python3
"""Kernel R / M2. Sharp mask and degree bounds on complete bipartite graphs.

Delete colour 0 at x on the left of K(s,d). If all left vertices are 0,
all 2**d right patterns over colours 1 and 2 occur. A fixed XOR correction
sends x to one new colour. If two patterns differing at a neighbour shared
this correction, the new neighbour colours would have the same difference
as 1 and 2. That difference identifies the unordered pair among the three
legal colours. One image would therefore clash with x. At least 2**d masks
are necessary. They all flip the same flag, so their span has rank >= d+1.

The conditional map below attains both bounds. Its correction depends
affinely on the d right bits on that branch, hence spans at most d+1
dimensions. The mixed K(2,d) tests exhaust all colourings for d up to 9.
At d=32 the wiring is labelled and only the affine branch is certified.
The large mask count follows from the argument above.
"""
from itertools import product
from argparse import ArgumentParser
import quadratics as inv
from check_graphs import scrambled
import model as kr


def complete_sides(chart, x):
    """Orient the bipartition from a distinguished vertex x."""
    adj = inv.adjacency(len(chart.vertices), chart.edges)
    if not adj or not 0 <= x < len(adj):
        return None
    right = adj[x]
    left = set(range(len(adj)))-right
    if not right or not all(adj[i] == right for i in left) or not all(adj[i] == left for i in right):
        return None
    return tuple(sorted(left)), tuple(sorted(right))


def affine_branch(chart, x):
    """Keep the other left vertices. All right vertices copy the first.
    Output at x, in the coordinates (a,b), is (0,1+b_first)."""
    sides = complete_sides(chart, x)
    if not sides:
        return None
    _, right = sides
    V = chart.vertices
    old = tuple(f for v in V for f in v[:2])
    pairs = [v[:2] for v in V]
    for i in right:
        pairs[i] = V[right[0]][:2]
    pairs[x] = (0, 1 ^ V[right[0]][1])
    updated = tuple(f for v in pairs for f in v)
    return tuple(inv.compose(f, updated) for f in inv.unmix(old))


def conditional_polynomials(target, g):
    """h(z)=z+t(z)*(g(z)+z). The returned polynomials have degree <= 2."""
    polynomials = []
    for j, f in enumerate(g):
        a = kr.form(2 << j)
        polynomials.append(a ^ kr.mul(kr.form(target), a ^ kr.form(f)))
    return tuple(polynomials)


def conditional_move(z, target, g):
    if not kr.val(target, z):
        return z
    return sum(kr.val(f, z) << i for i, f in enumerate(g))


def colourings(r, left, right):
    """Enumerate proper colourings only. No call from either discovery routine."""
    for x in product(range(3), repeat=len(left)):
        available = sorted({0, 1, 2}-set(x))
        for y in product(available, repeat=len(right)):
            w = [0]*r
            for i, c in zip(left+right, x+y):
                w[i] = c
            yield tuple(w)


def named_chart(rec, E, r, edges):
    """At d=32 use the known, unpermuted pin order. No inverse claim here."""
    V = []
    for i in range(r):
        a, b = [E.forms[rec.order.index(rec.blocked[j+6*i])] for j in (1, 2)]
        V.append((a, b, 1 ^ a ^ b))
    return inv.Chart(tuple(V), edges)


def check(d, mix=True, seed=12):
    r = d+2
    edges = tuple((u, j) for u in range(2) for j in range(2, r))
    rec, _ = kr.graph_instance(r, edges, shuffle=seed if mix else None)
    E = kr.Energy(rec)
    raw = tuple(kr.defect_rows(E).values())
    assert len(rec.ports) == 43+92*d and E.n == 2*r
    if mix:
        Q, back = scrambled(E.n, raw, seed)
        chart = inv.recover_raw(E.n, Q)
    else:
        Q, back = raw, tuple(2 << i for i in range(E.n))
        chart = named_chart(rec, E, r, edges)
    assert chart and inv.verify_raw(Q, E.n, chart)
    adj = inv.adjacency(r, chart.edges)
    x = max(range(r), key=lambda j:len(adj[j]))
    left, right = complete_sides(chart, x)
    assert len(left) == 2 and len(right) == d
    t = chart.vertices[x][0]
    flag = next(i for pair in E.pairs for i in pair if inv.compose(E.forms[i], back) == t)
    assert flag in E.blocked
    g = affine_branch(chart, x)
    assert inv.verify_map(Q, E.n, g, [t])
    h = conditional_polynomials(t, g)
    assert max(a.bit_count() for p in h for a in p) == 2
    if not mix:
        print('K(2,%s)'%d, 'ports', len(rec.ports), 'labelled, affine branch verified,',
              'masks by theorem', 2**d, 'span by theorem', d+1)
        return
    masks = set()
    by_neighbourhood = {}
    npoints = 0
    colour_inverse = inv.unmix(tuple(f for v in chart.vertices for f in v[:2]))
    for w in colourings(r, left, right):
        npoints += 1
        bits = sum(1 << (2*i+c) for i, c in enumerate(w) if c < 2)
        z = sum(kr.val(f, bits) << i for i, f in enumerate(colour_inverse))
        assert chart.decode(z) == w
        z1 = conditional_move(z, t, g)
        assert z1 == sum(kr.evaluate(p, z) << i for i, p in enumerate(h))
        assert conditional_move(z1, t, g) == z1
        assert chart.decode(z1) and not kr.val(t, z1)
        original = sum(kr.val(f, z1) << i for i, f in enumerate(back))
        assert kr.exact(E, original) and not E.x(flag, original)
        if w[x] != 0:
            assert z1 == z
        else:
            mask = z1 ^ z
            neighbours = tuple(w[i] for i in right)
            assert by_neighbourhood.setdefault(neighbours, mask) == mask
            masks.add(mask)
    assert npoints == 3*(2**d)+6
    rank = len(inv.independent_vectors(masks))
    assert len(masks) == len(by_neighbourhood) == 2**d and rank == d+1
    print('K(2,%s)'%d, 'ports', len(rec.ports), 'mixed, models', npoints,
          'distinct nonzero masks', len(masks), 'span', rank, 'degree 2')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--large', action='store_true')
    opt = parser.parse_args()
    if not __debug__:
        parser.error('Run without -O so that verification remains active.')
    for d in range(2, 10 if opt.large else 6):
        check(d)
    if opt.large:
        check(32, False)
    print('All conditional map checks passed.')


if __name__ == '__main__':
    main()
