"""Reproduce the affine lower bound, the guarded reduction and the raw K4 check.

Run with Python 3.10+ and assertions enabled. --large includes five vertices.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
import json
from pathlib import Path

import model as kr
from retractions import (
    build, conditional_swap, conflict_reset, decode_answer, fixed_mask, reset, switch_mask,
)


def is_discrete(rec):
    """A sufficient rigidity test on incidence, without port IDs or chronology.
    Initial types are port, writer, blocked, and D. Refinement never breaks
    an actual automorphism. A discrete final partition proves rigidity."""
    ports = len(rec.ports)
    if set(rec.ports) != set(range(ports)):
        raise ValueError('Expected dense port IDs')
    blocked = set(rec.blocked)
    adj = [[] for _ in range(ports + len(rec.order))]
    colours = [0]*ports
    for i, s in enumerate(rec.order, ports):
        colours.append(3 if s == rec.last else 2 if s in blocked else 1)
        for p in s:
            adj[p].append(i)
            adj[i].append(p)
    while True:
        ranks, out = {}, []
        for i, row in enumerate(adj):
            key = colours[i], tuple(sorted(colours[j] for j in row))
            out.append(ranks.setdefault(key, len(ranks)))
        if len(ranks) == len(out):
            return True
        if len(ranks) == len(set(colours)):
            return False
        colours = out


@lru_cache(maxsize=4)
def truth_columns(n):
    width = 1 << n
    ones = (1 << width)-1
    return (ones,) + tuple(sum(1 << z for z in range(width) if z >> i & 1)
                           for i in range(n))


def repairs(E):
    """Test oracle only. Exhaust all parity points by bit-parallel truth tables."""
    col = truth_columns(E.n)
    valid = col[0]
    values = [kr.add_all(col[k] for k in kr.positions(f)) for f in E.forms]
    for row in E.at.values():
        if len(row) == 3:
            valid &= ~(values[row[0]] & values[row[1]])
    return tuple(kr.positions(valid))


def check_six(E, S, idx, certificate):
    """Refute all affine retractions for one target, given the full list S.
    The two bad states would need two good images with the same XOR."""
    if idx not in E.blocked or len(certificate) != 6 or len(set(certificate)) != 6:
        return False
    if not set(certificate) <= set(S) or kr.add_all(certificate):
        return False
    u, v, *fixed = certificate
    if not E.x(idx, u) or not E.x(idx, v) or any(E.x(idx, z) for z in fixed):
        return False
    good = {z for z in S if not E.x(idx, z)}
    return not any(z ^ u ^ v in good for z in good)


def find_six(points, f):
    """Detect d in (bad+bad) intersect ((good+good)+(good+good)) minus (good+good)."""
    good = [z for z in points if not kr.val(f, z)]
    bad = [z for z in points if kr.val(f, z)]
    pair = {a ^ b: (a, b) for a, b in combinations(good, 2)}
    for u, v in combinations(bad, 2):
        d = u ^ v
        if d in pair:
            continue
        for e, first in pair.items():
            if d ^ e in pair:
                return (u, v) + first + pair[d ^ e]
    return None


def forced_rule(S, f, delta):
    """Exact semantic test for the fixed mask on the finite repair set S."""
    if not kr.bit((f >> 1) & delta):
        return False
    good = {z for z in S if not kr.val(f, z)}
    return all(fixed_mask(z, f, delta) in good for z in S)


def all_colours(r, edges):
    """Independent enumeration for the small-graph test."""
    adj = [set() for _ in range(r)]
    for i, j in edges:
        adj[j].add(i)

    def visit(partial):
        i = len(partial)
        if i == r:
            yield tuple(partial)
            return
        for c in range(3):
            if all(partial[j] != c for j in adj[i]):
                yield from visit(partial + [c])
    yield from visit([])


def check_known_reset(I, S):
    E = I.E
    j, polys = conflict_reset(E, I.default)
    assert not E.x(j, I.default)
    for z in S:
        image = sum(kr.evaluate(p, z) << i for i, p in enumerate(polys))
        assert image == reset(z, E.forms[j], I.default)
        assert image in S and not E.x(j, image)
        assert E.x(j, z) or z == image
    return j


def plain_test(r, edges, seed=37):
    I = build(r, edges, False, seed)
    E = I.E
    target, h = conditional_swap(I)
    S = repairs(E)
    for z in S:
        image = sum(kr.evaluate(p, z) << k for k, p in enumerate(h))
        assert image in S and not E.x(target, image)
        assert E.x(target, z) or z == image
    assert max(u.bit_count() for p in h for u in p) == 2
    assert {I.colour(z) for z in S} == set(all_colours(r, I.edges))
    assert S and all(kr.exact(E, z) for z in S)
    results, cert, by_flag = Counter(), {}, {}
    for idx in sorted(E.blocked):
        f = E.forms[idx]
        if all(E.x(idx, z) for z in S):
            results['mandatory'] += 1
            continue
        if f not in by_flag:
            by_flag[f] = find_six(S, f)
        six = by_flag[f]
        assert six and check_six(E, S, idx, six)
        cert[idx] = six
        results['obstructed'] += 1
        # A quadratic reset exists for every safe target.
        w = next(z for z in S if not E.x(idx, z))
        assert all(reset(z, f, w) in S and not kr.val(f, reset(z, f, w)) for z in S)
    assert len(E.blocked) == sum(results.values())
    if cert:
        idx = min(cert)
        bad = list(cert[idx])
        bad[1] = bad[0]
        assert not check_six(E, S, idx, bad)
    print('plain', r, 'vertices', len(edges), 'edges', len(I.record.ports),
          'ports', len(S), 'repairs', results['mandatory'], 'mandatory',
          results['obstructed'], 'affine obstructions')
    return I, S, cert


def guarded_test(r, edges, seed=37, rigidity=False, verbose=False):
    I = build(r, edges, True, seed)
    E, z0 = I.E, I.default
    if rigidity:
        assert is_discrete(I.record)
    S = repairs(E)
    graph = set(all_colours(r, I.edges))
    assert z0 in S and len(S) == 1 + len(graph)
    assert {I.colour(z) for z in S if z != z0} == graph
    assert kr.add_all(S) == z0
    j, delta = switch_mask(I)
    assert not E.x(j, z0)
    assert forced_rule(S, E.forms[j], delta) == (not graph)
    assert check_known_reset(I, S) in E.blocked
    if graph:
        # The six permutations of a single proper colouring refute every
        # potential target omitted in the known repair, even with affine
        # maps fixing only the good repair points.
        word = min(graph)
        orbit = [I.point(tuple(p[c] for c in word)) for p in permutations(range(3))]
        assert len(set(orbit)) == 6 and not kr.add_all(orbit) and set(orbit) <= set(S)
        certs = {}
        for i in sorted(E.blocked):
            if E.x(i, z0):
                continue
            f = E.forms[i]
            if f not in certs:
                bad = [z for z in orbit if kr.val(f, z)]
                good = [z for z in orbit if not kr.val(f, z)]
                assert len(bad) == 2
                certs[f] = tuple(bad + good)
                assert check_six(E, S, i, certs[f])
        answer = I.index['d']
        mask = z0 ^ orbit[0]
        assert forced_rule(S, E.forms[answer], mask)
        assert I.colour(fixed_mask(z0, E.forms[answer], mask)) in graph
    else:
        assert S == (z0,)
        answer, mask = j, delta
        assert forced_rule(S, E.forms[answer], mask)
        assert not any(E.x(I.index['d'], z) == 0 for z in S)
    assert any(answer in pair for pair in E.pairs)
    assert decode_answer(E, z0, answer) == bool(graph)
    if verbose:
        assert all(kr.exact(E, z) for z in S)
        print('guarded', r, 'vertices', len(edges), 'edges', len(I.record.ports),
              'ports', len(S), 'repairs', len(E.blocked), 'blocked',
              'affine target in default =', int(bool(graph)), 'rigidity', rigidity)
    return bool(graph), len(S)


def direct_covers(rec):
    """Second finite oracle: branch on the port with fewest available lessons.
    No parity parameters, graph, colours or auxiliary names are used."""
    ports = sorted(rec.ports)
    uses = {p: 0 for p in ports}
    flags = {p: 1 << k for k, p in enumerate(ports)}
    masks = []
    for i, lesson in enumerate(rec.order[:-1]):
        masks.append(sum(flags[p] for p in lesson))
        for p in lesson:
            uses[p] |= 1 << i
    remove = []
    for lesson in rec.order[:-1]:
        hit = 0
        for p in lesson:
            hit |= uses[p]
        remove.append(hit)
    rows = [uses[p] for p in ports]

    def search(free, live, chosen):
        if not free:
            yield frozenset(rec.order[i] for i in kr.positions(chosen))
            return
        best = 4
        for p in kr.positions(free):
            row = rows[p] & live
            count = row.bit_count()
            if count < best:
                best, options = count, row
                if count <= 1:
                    break
        for i in kr.positions(options):
            yield from search(free ^ masks[i], live & ~remove[i], chosen | (1 << i))

    return set(search((1 << len(ports))-1, (1 << len(masks))-1, 0))


def certificate_json(I, S, cert):
    """A checkable negative instance for affine retractions on all free targets."""
    return {
        'order': [sorted(s) for s in I.record.order],
        'repairs': list(S),
        'mandatory': sorted(I.E.blocked-set(cert)),
        'six': {str(i): list(v) for i, v in sorted(cert.items())},
    }


def verify_json(data):
    rec = kr.Record(data['order'])
    E = kr.Energy(rec)
    S = tuple(data['repairs'])
    if not E.consistent or not E.pairs or not S or E.n > 16:
        return False
    if tuple(repairs(E)) != S or {E.lift(z) for z in S} != direct_covers(rec):
        return False
    mandatory = set(data['mandatory'])
    certs = {int(i): v for i, v in data['six'].items()}
    if mandatory & set(certs) or mandatory | set(certs) != E.blocked:
        return False
    if not all(E.x(i, z) for i in mandatory for z in S):
        return False
    return all(check_six(E, S, i, v) for i, v in certs.items())


def enumerate_graphs(limit):
    screened = eligible = yes = no = total_solutions = 0
    for r in range(2, limit+1):
        possible = list(combinations(range(r), 2))
        for m in range(1 << len(possible)):
            screened += 1
            es = [possible[k] for k in kr.positions(m)]
            if set().union(*map(set, es)) != set(range(r)):
                continue
            eligible += 1
            colourable, count = guarded_test(r, es, seed=100000*r+m, rigidity=True)
            total_solutions += count
            yes += int(colourable)
            no += int(not colourable)
        print('through', r, 'vertices', 'screened', screened, 'eligible', eligible,
              'colourable', yes, 'uncolourable', no, 'total repairs', total_solutions)


def audit_k4():
    """Exhaust all remaining possibilities for the old raw-span verifier.
    No search through the enormous set of affine maps is required."""
    I = build(4, list(combinations(range(4), 2)), False)
    E = I.E
    assert E.n == 8 and not repairs(E)
    # Work in the shuffled parity basis. Products f*g are elements of
    # the Boolean polynomial ring (x_i*x_i reduces to x_i).
    terms = [t for t in range(256) if t.bit_count() <= 2]
    packed = {t: 1 << i for i, t in enumerate(terms)}

    def poly(p):
        return kr.add_all(packed[t] for t in p)

    Q = kr.GF()
    for p in kr.defect_rows(E).values():
        Q.append(poly(p))
    assert len(Q.rows) == 22
    assert all(Q.reduce(poly(kr.form(f)))[0] for f in range(1, 512))
    V = tuple(tuple(E.forms[I.index[i, a]] for a in range(3)) for i in range(4))
    assert all(kr.add_all(v) == 1 for v in V)
    blocked = {E.forms[i] for i in E.blocked}
    assert blocked == ({1} | {f for v in V for f in v}
                       | {v[0] ^ v[1] for v in V}
                       | {V[i][c] ^ V[j][c] for i, j in I.edges for c in range(3)})
    expected = [kr.mul(kr.form(u), kr.form(v)) for row in V for u, v in combinations(row, 2)]
    expected += [kr.mul(kr.form(V[i][a]), kr.form(V[j][a]))
                 for i, j in I.edges for a in range(3)]
    assert len(kr.independent(expected)) == 22
    assert all(not Q.reduce(poly(p))[0] for p in expected)
    # Ann[f] is the set of g with f*g in Q, for all 512 affine forms.
    # Cache the 9 basis products and use linearity in g.
    ann = []
    for f in range(512):
        basis = [Q.full_reduce(poly(kr.mul(kr.form(f), kr.form(1 << j))))
                 for j in range(9)]
        residues = [0]
        for col in basis:
            residues += [x ^ col for x in residues]
        ann.append({j for j, x in enumerate(residues) if not x})
    assert all(i in ann[j] for i in range(512) for j in ann[i])

    def fits(u, v):
        return all(b in ann[a] for a, b in zip(u, v))

    rows = pairs = triples = 0
    for f in range(512):
        # Normalize the first row to (0,f,1+f). Other rows must fit it.
        choices = [(1 ^ b ^ c, b, c) for b in sorted(ann[f])
                   for c in sorted(ann[1 ^ f]) if c in ann[b]]
        rows += len(choices)
        for k, y in enumerate(choices):
            linked = [z for z in choices[k+1:] if fits(y, z)]
            pairs += len(linked)
            triples += sum(fits(v, w) for v, w in combinations(linked, 2))
    assert (rows, pairs, triples) == (8272, 4136, 0)
    print('raw K4', len(I.record.ports), 'ports, 512 initial rows, compatible rows', rows,
          'pairs', pairs, 'triples', triples, '=> no raw affine certificate')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--large', action='store_true', help='also cover the five-vertex graphs')
    parser.add_argument('--write', type=Path, help='save the path certificate as JSON')
    parser.add_argument('--verify', type=Path, help='check the certificate and exit')
    args = parser.parse_args()
    if not __debug__:
        parser.error('Run without -O so that verification remains active.')
    if args.verify:
        try:
            valid = verify_json(json.loads(args.verify.read_text(encoding='utf-8')))
        except (ValueError, KeyError, TypeError, IndexError):
            valid = False
        if not valid:
            raise SystemExit('Certificate rejected')
        print('Certificate accepted for every blocked lesson, including direct port enumeration.')
        return
    path = [(0, 1), (1, 2), (2, 3)]
    result = plain_test(4, path)
    data = certificate_json(*result)
    assert verify_json(data)
    if args.write:
        # One support or six-point witness per line makes the fixture reviewable.
        lines = ['{', '  "order": [']
        lines.append(',\n'.join('    ' + json.dumps(s) for s in data['order']))
        lines.append('  ],')
        for name in ('repairs', 'mandatory'):
            lines.append(f'  "{name}": {json.dumps(data[name])},')
        lines.append('  "six": {')
        lines.append(',\n'.join(f'    "{k}": {json.dumps(v)}' for k, v in data['six'].items()))
        lines.extend(['  }', '}'])
        args.write.write_text('\n'.join(lines)+'\n', encoding='utf-8')
    mutated = json.loads(json.dumps(data))
    row = next(iter(mutated['six'].values()))
    row[1] = row[0]
    assert not verify_json(mutated)
    print('path certificate checked, altered copy rejected')
    plain_test(4, kr.cycle(4))
    plain_test(5, [(0, 1), (1, 2), (2, 3), (3, 4)])
    plain_test(6, kr.cycle(6))
    for es in [kr.cycle(4), list(combinations(range(4), 2))]:
        guarded_test(4, es, rigidity=True, verbose=True)
        I = build(4, es)
        assert direct_covers(I.record) == {I.E.lift(z) for z in repairs(I.E)}
    print('independent exact covers agree for both guarded examples')
    audit_k4()
    enumerate_graphs(5 if args.large else 4)
    print('All checks passed.')


if __name__ == '__main__':
    main()
