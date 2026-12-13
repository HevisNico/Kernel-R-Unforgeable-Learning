"""Ablations, public controls and the remaining exponential family."""
from itertools import combinations
from banks import bridges, cycle_with_copies, compile_three, family, sizes, witness
import shortage as s
from check_physical import build, confirm, shuffle, published
from color_floor import color_floor
from safe_delete import layer_bound, packing


def graph(n, edges):
    g = {i: set() for i in range(n)}
    for a, b in edges:
        g[a].add(b)
        g[b].add(a)
    return g


def colorable(g, r, missing=None):
    """Small independent check of vertex criticality, using symmetry of colors."""
    live = set(g) - {missing}
    chosen = {}

    def visit(used):
        if not live:
            return True
        def score(i):
            return len({chosen[v] for v in g[i] if v in chosen}), len(g[i]), -i
        i = max(live, key=score)
        blocked = {chosen[v] for v in g[i] if v in chosen}
        live.remove(i)
        for c in range(min(r, used+1)):
            if c not in blocked:
                chosen[i] = c
                if visit(max(used, c+1)):
                    return True
                del chosen[i]
        live.add(i)
        return False

    return visit(0)


def inspect(n, edges, r, method, k=1, baseline=False):
    g = graph(n, edges)
    assert not colorable(g, r)
    assert all(colorable(g, r, omit) for omit in range(n))
    floor, _ = color_floor(g)
    f = family(k, n, 1, r, edges)
    nvars, triples, recipe = compile_three(f)
    lessons, orders = build(nvars, triples)
    public = lessons, 'D', orders[0][:2]
    w = s.Work()
    # Inspect the entire physical prepass even for a deliberately hard miss.
    columns, rows = published.public_rows(*public)
    raw = s.guards(s.project(columns, rows))
    while True:
        count = w.projected
        s.small_steps(raw, w)
        if count == w.projected:
            break
    assert w.projected == len(recipe)
    clauses = s.clauses_of(raw)
    proofs = s.exclusions(clauses)
    if method is None:
        assert not proofs and floor == r and r**n > len(clauses)
        print('Rows', n, 'groups', k, 'color floor', floor, 'lessons', len(lessons),
              'guards tested', len(clauses), 'no exclusion, full search skipped')
        method = 'equality'
        proofs = s.exclusions(clauses, relations=True)
        changed = proofs[0]
        from dataclasses import replace
        path, parts = changed.cuts
        assert not s.verify(clauses, replace(changed, cuts=(path, parts[:-1])))
        print('Certified equalities', len(parts), 'along a path between incompatible rows')
    assert len(proofs) == k*sizes(n, r)[0]
    assert all(p.method == method and s.verify(clauses, p) for p in proofs)
    old = None
    if baseline:
        old = s.Work()
        assert published.read(*public, old) == 1
        assert old.learned >= n**k and old.guards == len(f) and old.stop == 'learned bit'
    for data in [public, shuffle(lessons, orders[0][:2], 500+n)]:
        w, trace = s.Work(), []
        assert s.read(*data, w, trace, relations=(method == 'equality')) == 1
        assert len(trace) == len(proofs) and w.stop == 'forced' and not w.visits
        assert all(p.method == method for p in trace)
    confirm(lessons, orders, triples, witness(nvars, recipe, n, 1, r), 1)
    print('Rows', n, 'colors', r, 'floor', floor, 'groups', k, 'lessons', len(lessons),
          'old conflicts/decisions', (old.learned, old.visits) if old else 'skipped',
          method, 'exclusions', len(proofs), 'new decisions', w.visits, 'replayed')


def irregular():
    # Five requests that collectively see only four resources. A sixth
    # connects the deficient part to three further resources.
    resources = [(0,1,2), (0,1,3), (0,2,3), (1,2,3), (0,1,2), (0,4,5,6)]
    rows, buckets, v = [], [[] for _ in range(7)], 1
    for allowed in resources:
        row = []
        for j in allowed:
            v += 1
            buckets[j].append(v)
            row.append(v)
        rows.append(tuple(row))
    neg = [(-a, -b) for bucket in buckets for a, b in combinations(bucket, 2)]
    actual = s.clauses_of(s.guards([(-1, *r) for r in rows] + neg))
    proof = next(p for p in s.exclusions(actual) if p.trigger == 1)
    _, _, indices, groups = proof.cuts[0]
    assert proof.method == 'matching' and (len(indices), len(groups)) == (5, 4)
    assert not packing(rows+neg)[1] and not layer_bound(rows+neg)
    print('Irregular demands, five of six restricted to four of seven classes.')
    print('Earlier packing and layer tests on these exposed rows give no contradiction.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    irregular()
    inspect(*bridges(3, 2), 3, 'propagation', baseline=True)
    inspect(*bridges(4, 5), 4, 'propagation', k=2)
    inspect(*cycle_with_copies(5), 3, 'colors', k=3)
    inspect(*cycle_with_copies(5, 2), 3, None, k=2)
    inspect(*cycle_with_copies(7, 2), 3, None)
    inspect(*cycle_with_copies(5, 4), 3, None)
