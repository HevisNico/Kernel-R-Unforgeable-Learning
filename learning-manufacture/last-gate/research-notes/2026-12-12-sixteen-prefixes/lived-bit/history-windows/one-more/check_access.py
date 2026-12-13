"""Finite controls for the packet experiment and its proof. No asymptotic inference."""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
from cells import build, TRITS, CELLS, TRUE, FALSE
from frames import models, read
from field import Field
from check_windows import raw_covers
from check_physical import replay_bits


def packets():
    m = {ij: TRUE if ij == (0, 1) else FALSE for ij in CELLS}
    baseline = build(m, 0, packets=((0, 0), (0, 0)))
    template = baseline.info
    dependencies = defaultdict(set)
    scores = count = 0
    for tup in product(TRITS, repeat=4):
        x, y, z, t = tup
        # Probe each packet separately on all its values, plus a joint example.
        full = sum(v != 0 for v in tup) <= 1 or tup == (1, 2, 2, 2)
        g = build(m, 0, packets=((x, y), (z, t)), labels_only=not full)
        assert template.literals == g.info.literals
        a, b = x*y % 3, (1+z*t) % 3
        all_models = set()
        for w in models(g.net):
            u, v = (read(w, p) for p in g.origins)
            assert (u, v) == ((a+b) % 3, (b-a) % 3)
            for bit, (s, bank, triple, colour) in g.net.tags.items():
                k = (a, b)[s]
                if bank != k:
                    assert w[bit] == (((u, v)[s]+g.net.relative[triple][k]) % 3 == colour)
            all_models.add(w)
        assert len(all_models) == 4
        scores += any(not w[g.spares[0, 0][0]] for w in all_models)
        count += len(all_models)
        if full:
            assert template.board.universe == g.info.board.universe
            for i, (p, q) in enumerate(zip(template.board.pairs, g.info.board.pairs, strict=True)):
                if p != q:
                    if sum(v != 0 for v in tup) == 1:
                        dependencies[i].update(j for j, v in enumerate(tup) if v)
                    else:
                        assert len(dependencies[i]) == 1
        if tup == (1, 2, 2, 2):
            for bits in raw_covers(g.info.board):
                readings = replay_bits(g.info, bits)
                all_models.remove((0,) + tuple(x-2 for x in readings[:2*g.net.n:2]))
            assert not all_models
    shifted = 0
    for x, y, z, t in product(TRITS, repeat=4):
        for r, s in CELLS:
            a, b = (x*y+r) % 3, (1+z*t+s) % 3
            shifted += int(a == 0 or (a+b) % 3 != 0)
    assert scores == 67 and shifted == 567
    print('With two uniform extra shifts, analytic enumeration:', shifted, 'of 729.')
    assert {next(iter(v)) for v in dependencies.values()} == set(range(4))
    assert all(len(v) == 1 for v in dependencies.values())
    print('81 packet inputs without extra shifts,', count, 'models,', scores, 'fixed hits.')
    print('Single-packet changes touched', len(dependencies), 'pair slots. No overlap.')
    print('Four joint-input repairs replayed on', len(template.board.universe), 'ports.')


def full_rank(f, matrix):
    a = [r[:] for r in matrix]
    for j in range(len(a)):
        i = next(i for i in range(j, len(a)) if a[i][j])
        a[j], a[i] = a[i], a[j]
        for i in range(j+1, len(a)):
            t = f.neg[f.mul[a[i][j]][f.inv[a[j][j]]]]
            a[i] = [f.add[u][f.mul[t][v]] for u, v in zip(a[i], a[j], strict=True)]
    return True


def minors():
    for m, n in [(2, 4), (3, 6)]:
        f = Field(m)
        mat = [[f.inv[f.add[i][f.neg[n+j]]] for j in range(n)] for i in range(n)]
        count = 0
        for r in range(1, n+1):
            for a, b in product(combinations(range(n), r), repeat=2):
                assert full_rank(f, [[mat[i][j] for j in b] for i in a])
                count += 1
        print(f'q={f.q}, n={n}:', count, 'nonsingular square minors.')
        if m == 2:
            for a in list(product(f.ids, repeat=2))[1:]:
                # Difference of two character rows, restricted to two columns.
                d = [f.add[f.mul[a[0]][mat[0][j]]][f.mul[a[1]][mat[1][j]]] for j in (1, 3)]
                hist = Counter(f.add[f.mul[d[0]][u]][f.mul[d[1]][v]] % 3
                               for u, v in product(f.ids, repeat=2))
                assert sorted(hist.values()) == [27, 27, 27]
            print('80 nonzero differences give exact character orthogonality.')


def rectangles():
    # A deliberately adaptive, nonuniform program. Repeated probes are legal.
    rng = Random(31)
    q, width, length = 9, 3, 6
    probe = [[rng.randrange(4) for _ in range(width)] for _ in range(length)]
    next_state = [[[rng.randrange(width) for _ in range(q)]
                   for _ in range(width)] for _ in range(length)]
    runs = []
    for z in product(range(q), repeat=4):
        s, history, touched = 0, [], [set() for _ in range(3)]
        for t in range(length):
            j = probe[t][s]
            touched[t//2].add(j)
            s = next_state[t][s][z[j]]
            if t % 2:
                history.append(s)
        runs.append((z, touched, tuple(history)))
    good = bad = total = 0
    for colours in product((0, 1), repeat=3):
        rect = defaultdict(set)
        for z, touched, history in runs:
            reads = [set().union(*(touched[i] for i, c in enumerate(colours) if c == k))
                     for k in (0, 1)]
            i = next((k for k in (0, 1) if k not in reads[1]), None)
            j = next((k for k in (2, 3) if k not in reads[0]), None)
            if i is None or j is None:
                bad += 1
                continue
            good += 1
            rest = tuple(v for k, v in enumerate(z) if k not in (i, j))
            rect[i, j, rest, history].add((z[i], z[j]))
        for points in rect.values():
            assert points == set(product({x for x, y in points}, {y for x, y in points}))
        total += len(rect)
    assert good and bad and good+bad == 8*q**4
    print('Adaptive path-colour pairs:', good, 'good,', bad, 'exceptional,', total, 'rectangles.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    minors()
    rectangles()
    packets()
