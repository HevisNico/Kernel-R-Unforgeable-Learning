"""Independent semantic and generated graph checks. Only the tests enumerate."""
from argparse import ArgumentParser
from itertools import combinations, product
from random import Random

import model as kr
import batches
import transport
from model import (
    Energy, GF, ONE, Record, defect_rows, form, kernel, positions,
)
from quadratics import (
    Chart, PolyRows, adjacency, binary_face, close_three, compass, compose, equal_spaces,
    graph_equations, independent_vectors, ordering, pairs, polar, private_neighbours,
    recover_cycle, recover_raw, safe_batch, stabilizer, transform, unit, unmix,
    verify_chart, verify_map, verify_raw,
)


def scrambled(n, Q, seed):
    """Generate an affine coordinate mix, then invertibly mix equations."""
    rng = Random(seed)
    mat = GF()
    back = []
    while len(back) < n:
        f = rng.randrange(1 << (n+1))
        if mat.reduce(f >> 1)[0]:
            mat.append(f >> 1)
            back.append(f)
    mixed = list(transform(Q, back))
    for _ in range(5*len(mixed) if len(mixed) > 1 else 0):
        i, j = rng.sample(range(len(mixed)), 2)
        mixed[i] ^= mixed[j]
    rng.shuffle(mixed)
    return tuple(mixed), tuple(back)


def simple_cycle(r, seed):
    rec, _ = kr.graph_instance(r, kr.cycle(r), shuffle=seed)
    E = Energy(rec)
    Q = tuple(defect_rows(E).values())
    return rec, E, Q


def semantic_space(n, points):
    """Independent tests only, never called by recover_cycle."""
    slots = pairs(n)
    rows = GF()
    for z in points:
        mask = 1 | (z << 1)
        for k, (i, j) in enumerate(slots):
            if (z >> i) & (z >> j) & 1:
                mask |= 1 << (n+1+k)
        rows.append(mask)
    terms = [0]+list(unit(n))+[(1 << i) | (1 << j) for i, j in slots]
    return tuple(frozenset(terms[i] for i in positions(u)) for u in
                 kernel((a for a, _ in rows.rows.values()), len(terms)))


def words(r):
    def go(x):
        if len(x) == r:
            if x[-1] != x[0]:
                yield tuple(x)
            return
        for i in range(3):
            if not x or x[-1] != i:
                yield from go(x+[i])
    yield from go([])


def test_trace(r, seed=71):
    rec, E, Q = simple_cycle(r, seed)
    n = 2*r
    assert E.n == n
    mixed, back = scrambled(n, Q, seed)
    chart = recover_cycle(n, mixed)
    assert chart is not None
    y = chart.witness()
    z = sum(kr.val(f, y) << i for i, f in enumerate(back))
    assert kr.exact(E, z)
    return chart, rec, E, mixed, back


def expand(r, edges, per_edge=False):
    """Attach a private square per vertex, or per incidence with per_edge.

    For a connected core with r >= 2 vertices and m edges, the second
    choice adds 6m vertices and 8m edges. The wiring has 3+20r+444m
    ports, at most 488m. Four deletions per square give 8m deletions,
    at least one per 61 ports. Every core colouring extends and the
    affine map leaves the core unchanged, even if it is uncolourable.
    """
    new = list(edges)
    n = r
    for v in range(r):
        for _ in range(sum(v in e for e in edges) if per_edge else 1):
            new.extend([(v, n), (n, n+1), (n+1, n+2), (v, n+2)])
            n += 3
    return n, tuple(sorted((min(a, b), max(a, b)) for a, b in new))


def obstacle():
    return Record([{1, 2, 3}, {4, 5}, {6, 7}, {4}, {2, 6}, {3, 6}, {3}, {0, 1},
                   {1, 4}, {7}, {0, 5, 7}, {2, 5}, {0}])


def eight_check():
    rec = obstacle()
    E = Energy(rec)
    Q = tuple(defect_rows(E).values())
    assert batches.run(rec, transport)[0] == 'unknown'
    assert [i for i in range(len(E.forms)) if transport.propagate(E, i) is None] == [0]
    assert not PolyRows(Q, 4).has(form(2))
    assert PolyRows(close_three(Q, 4), 4).has(form(2))
    h = binary_face(Q, 4)
    assert h == (0, 4, 0, 0)
    ids = tuple(i for i in sorted(E.blocked) if not compose(E.forms[i], h))
    assert ids == (3, 5, 11) and verify_map(Q, 4, h, [E.forms[i] for i in ids])
    good = [z for z in range(16) if kr.exact(E, z)]
    assert good == [0, 2, 8, 12]
    assert all(kr.exact(E, z) == (not (z & 1) and (z >> 2 & 1) <= (z >> 3 & 1) <= 1-(z >> 1 & 1))
               for z in range(16))
    reduced = rec
    for i in ids:
        reduced = reduced.without(E.lessons[i])
    R = Energy(reduced)
    assert {R.lift(z) for z in range(1 << R.n) if kr.exact(R, z)} == {E.lift(0), E.lift(2)}
    print('8 ports: old=unknown, hidden pin=A, codes=', good,
          'batch=', [sorted(E.lessons[i]) for i in ids], 'remaining=2')
    print('cover=', sorted(tuple(sorted(s)) for s in E.lift(0)))


def canonical(r):
    return tuple((2 << (2*i), 4 << (2*i), 1 ^ (6 << (2*i))) for i in range(r))


def path_check():
    for i, j, k in product(((0, 0), (1, 0), (0, 1)), repeat=3):
        if i == j or j == k:
            continue
        a, b = i
        c, d = j
        e, f = k
        assert (1 ^ a ^ c ^ d ^ f ^ (a*d) ^ (c*f) ^ (a*f) ^ (b*e)) == 0


def cycle_check(r, seed, semantic=True):
    """Check recovery even from all degree-two relations of a cycle.

    The 4r raw relations gain one relation per two-edge path (path_check).
    Interpolate it in the three affine colour indicators at each vertex.
    Each nonzero term has a forbidden equal-colour edge times one more
    indicator, so close_three recovers it. The r new chord blocks are
    independent.

    To see completeness, change one vertex between two colours when its
    neighbours agree. All three differences occur, giving full affine
    span. Two such changes at distance >= 3 can use distinct differences
    independently, by filling the remaining paths. Their mixed difference
    kills that cross block. At distance two use equal differences instead,
    forcing the block to be a multiple of the swap J. Subtract the path
    and local relations. Switching a vertex flanked by 00 equalizes its
    two linear coefficients. Swapping 10 and 01 across an edge flanked
    by 00 then forces its block symmetric. Subtract the raw edge rows,
    leaving only an affine relation, necessarily zero.

    Each chord has block beta*J. On an edge the XOR of off-diagonal entries
    is the XOR of the two incident path coefficients beta. For D, testing
    a single local J rules out chords in that row of T since the opposite
    edge cannot carry the required imbalance. Testing the two rank-one
    diagonal projectors on an adjacent edge kills the remaining off-site
    blocks, since a nonzero chord has rank two. Edge tests give diagonal
    blocks A + lambda_i I. On a path i,j,k, the chord and both imbalances
    must agree after transformation. Their values are trace(A) plus the
    two endpoint lambdas of each pair. Hence all lambdas agree and D has
    dimension four.

    A full-span 2-CNF model set in n bits would have dim D >= n. A pair
    taking all four values varies on a square with the other bits fixed.
    Indeed, outside literals forced by the pair are jointly feasible by
    majority closure if pairwise feasible. Incompatible requirements from
    opposite values of one bit would identify an outside literal with
    that bit, contradicting full span. Thus free pairs contribute no
    cross terms. Every other pair provides its own forbidden product,
    so all diagonal matrices preserve the polar space in that basis.
    This excludes exact 2-CNF in any affine basis of the same 2r bits.
    """
    chart, rec, E, mixed, back = test_trace(r, seed)
    n = 2*r
    P = close_three(mixed, n)
    assert len(P) == 5*r and len(polar(mixed, n)) == 4*r
    assert len(stabilizer(polar(P, n), n)) == 4
    # Deny the second decoder even the original row space.
    blurred, _ = scrambled(n, P, seed+7)
    chart2 = recover_cycle(n, blurred)
    assert chart2 and verify_chart(blurred, n, chart2)
    raw = recover_raw(n, mixed)
    assert raw and ordering(r, raw.edges)
    assert set(map(frozenset, chart.vertices)) == set(map(frozenset, raw.vertices))
    bad = Chart(chart.vertices, chart.edges[:-1])
    assert not verify_chart(mixed, n, bad)
    assert not verify_raw(mixed+(ONE,), n, raw)
    assert recover_cycle(n, mixed+(ONE,)) is None
    if semantic:
        # Completely independent dimension check in the natural basis.
        points = [sum(1 << (2*i+c) for i, c in enumerate(w) if c < 2) for w in words(r)]
        assert len(points) == 2**r+2*(-1)**r
        nat = graph_equations(canonical(r), kr.cycle(r))
        sem = semantic_space(n, points)
        assert equal_spaces(sem, close_three(nat, n))
        assert len(sem) == len(polar(sem, n)) == 5*r
        # Independently enumerate the recovered coordinate system as well.
        route = ordering(r, chart.edges)
        images = []
        inv = unmix(tuple(x for v in chart.vertices for x in v[:2]))
        for w in words(r):
            bits = sum(1 << (2*i+c) for i, c in zip(route, w) if c < 2)
            images.append(sum(kr.val(f, bits) << j for j, f in enumerate(inv)))
        assert len(set(images)) == len(points)
        assert equal_spaces(P, semantic_space(n, images))
    print('cycle', r, 'seed', seed, 'ports', len(rec.ports), 'raw', 4*r, 'closed', len(P),
          'D=4', 'models', len(points) if semantic else 'not counted', 'cover OK')


def all_graphs(limit):
    """Exhaustive at graph level; each graph has its own affine scramble."""
    total = 0
    selected = 0
    for r in range(1, limit+1):
        possible = tuple(combinations(range(r), 2))
        good = 0
        for mask in range(1 << len(possible)):
            total += 1
            edges = tuple(possible[i] for i in positions(mask))
            if not private_neighbours(adjacency(r, edges)):
                continue
            V = canonical(r)
            mixed, back = scrambled(2*r, graph_equations(V, edges), r*10**6+mask)
            chart = recover_raw(2*r, mixed)
            assert chart and verify_raw(mixed, 2*r, chart)
            target = [frozenset(compose(f, back) for f in triple) for triple in V]
            perm = [target.index(frozenset(v)) for v in chart.vertices]
            assert {tuple(sorted([perm[i], perm[j]])) for i, j in chart.edges} == set(edges)
            good += 1
        print('raw graph test: vertices', r, 'eligible', good, 'of', 1 << len(possible))
        selected += good
    print('eligible graph decodes', selected, 'out of', total, 'labelled graphs screened')


def square_check(name, r, edges, seed, per_edge=False):
    nr, ed = expand(r, edges, per_edge)
    assert private_neighbours(adjacency(nr, ed))
    rec, _ = kr.graph_instance(nr, ed, shuffle=seed)
    E = Energy(rec)
    assert len(rec.ports) == 3+20*nr+36*len(ed)
    mixed, back = scrambled(E.n, tuple(defect_rows(E).values()), seed)
    chart = recover_raw(E.n, mixed)
    assert chart
    petals = compass(chart)
    assert petals and len(petals) == (2*len(edges) if per_edge else r)
    h, ids = safe_batch(E, mixed, back, chart)
    assert len(ids) == 4*len(petals)
    assert len(independent_vectors(f >> 1 for f in h)) == 2*r
    assert verify_map(mixed, E.n, h, [compose(E.forms[i], back) for i in ids])
    assert not verify_map(mixed, E.n, h, [1])
    drop = {E.lessons[i] for i in ids}
    assert drop <= set(rec.blocked)
    reduced = Record(s for s in rec.order if s not in drop)
    R = Energy(reduced)
    assert R.consistent and R.n == E.n-len(ids)
    if per_edge:
        assert len(ids)*61 >= len(rec.ports)
    # Independent test. Enumerate only the small core after certificate selection.
    hubs = sorted(set(v for v, _, _, _ in petals))
    assert len(hubs) == r
    core = tuple((hubs.index(u), hubs.index(v)) for u, v in chart.edges if u in hubs and v in hubs)
    def legal(H):
        return [col for col in product(range(3), repeat=r) if all(col[i] != col[j] for i, j in H)]
    cols = legal(core)
    assert len(cols) == len(legal(edges))
    for col in cols:
        colours = [0]*nr
        for i, v in enumerate(hubs):
            colours[v] = col[i]
        for v, a, b, c in petals:
            colours[a] = colours[c] = (colours[v]+1)%3
            colours[b] = colours[v]
        y = chart.point(colours)
        z = sum(kr.val(f, y) << i for i, f in enumerate(h))
        assert chart.decode(y) and chart.decode(z)
        old = sum(kr.val(f, z) << i for i, f in enumerate(back))
        assert kr.exact(E, old) and E.lift(old).isdisjoint(drop)
    print(name, 'vertices', nr, 'ports', len(rec.ports), 'squares', len(petals),
          'batch', len(drop), 'parity', E.n, '->', R.n, 'map rank', 2*r, 'core models', len(cols))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--large', action='store_true', help='graphs up to 6, cycles to 13, extra seeds')
    opt = parser.parse_args()
    if not __debug__:
        parser.error('Run without -O so that verification remains active.')
    eight_check()
    path_check()
    for r in range(6, 14 if opt.large else 9):
        cycle_check(r, 71)
    if opt.large:
        for seed in (1, 2026):
            for r in (6, 7, 8):
                cycle_check(r, seed, False)
    all_graphs(6 if opt.large else 5)
    square_check('K2, per incidence', 2, [(0, 1)], 41, True)
    square_check('C3', 3, kr.cycle(3), 41)
    if opt.large:
        square_check('C4', 4, kr.cycle(4), 41)
        square_check('K4', 4, list(combinations(range(4), 2)), 41)
    print('All checks passed. No claim of a general decision algorithm.')


if __name__ == '__main__':
    main()
