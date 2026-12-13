"""Finite tests of pruning. Any oracle search here is intentionally exponential."""
from collections import Counter
from itertools import product
from random import Random
from cells import CELLS, TRUE, build
from prune import solve, rotate, satisfies, strikes


def sole_patterns():
    g = build({ij: TRUE for ij in CELLS}, 0)
    d = Counter()
    for p, gain in product(g.info.literals, (2, 3)):
        d[len(g.excluded(p, gain))] += 1
    assert set(d) == {2, 3, 4, 6}
    # The blind list reaches the count tightly for every hypothetical sole cell.
    assert sorted(strikes(g, g.blind()).values()) == [2]*9
    for target in CELLS:
        failures = 0
        for shift in CELLS:
            physical = rotate(target, shift)
            failures += physical in g.excluded(*g.blind()[0])
        assert failures == 2
    print('Veto counts for all signed answers on one template:', sorted(d.items()))


def all_patterns():
    # Exhaust all patterns of true cells. Under this blind strategy a single
    # cell gives four possible histories for the two spare bits.
    scores, common = Counter(), Counter()
    for mask in range(1, 512):
        support = [c for j, c in enumerate(CELLS) if mask >> j & 1]
        rows = {i for i, j in support}
        cols = {j for i, j in support}
        list_hits = set()
        per_shift = 0
        for a, b, x in product(rows, cols, (0, 1)):
            hits = {(k, c) for k, c in CELLS if (a+b+x*(k == a)) % 3 != c}
            assert len(hits) == 6
            list_hits.update(hits)
        for u, v in CELLS:
            ok = any((a+u+b+v+x*((a+u) % 3 == 0)) % 3 != 0
                     for a, b, x in product(rows, cols, (0, 1)))
            per_shift += ok
        assert per_shift == len(list_hits) == (7 if len(support) == 1 else 9)
        scores[per_shift] += 1
        common[6] += 1
    print('Nonempty patterns by blind score:', sorted(scores.items()))
    print('A single fixed repair gives six hits in all', common[6], 'patterns.')


def reduction():
    stats = Counter()

    def oracle(matrix, n, g):
        possible = [k for k in CELLS if any(
            satisfies(matrix[k], w) for w in product((0, 1), repeat=n))]
        if len(possible) != 1:
            stats['unpromised'] += 1
            return None  # arbitrary on both no-solution and multiple-cell calls
        a, b = ij = possible[0]
        fail = ij == (2, 2)
        stats['wrong' if fail else 'right'] += 1
        # On the sole cell, use a moving origin or inactive auxiliary variable.
        side = (a+b) % 2
        origin = (a+b, b-a)[side]
        options = [v for v, (s, bank, _, _) in g.net.tags.items()
                   if s == side and bank != ij[side]]
        v = options[(37*a+211*b) % len(options)]
        _, _, triple, c = g.net.tags[v]
        truth = (origin+g.net.relative[triple][ij[side]]) % 3 == c
        pos = 2*(v-1)+(b % 2)
        gain = 2+int(truth ^ fail ^ bool(b % 2))
        assert (ij in g.excluded(pos, gain)) == fail
        return pos, gain

    rng = Random(23)
    examples = [(4, ()), (4, ((1,), (-1,))),
                (4, ((1,), (2,), (3,), (4,))),
                (4, ((-1,), (-2,), (-3,), (-4,))),
                (4, ((-1, 2), (-2, 3), (-3, 4), (-4, 1)))]
    for _ in range(3):
        examples.append((4, tuple(tuple(i*rng.choice((-1, 1)) for i in rng.sample(range(1, 5), 2))
                                  for _ in range(4))))
    for n, f in examples:
        all_words = [w for w in product((0, 1), repeat=n) if satisfies(f, w)]
        answer = solve(f, n, oracle, labels_only=True)
        assert answer in all_words if all_words else answer is None
    assert stats['wrong'] and stats['right'] == 8*stats['wrong'] and stats['unpromised']
    print(len(examples), 'CNFs. Exponential test oracle:', sorted(stats.items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    sole_patterns()
    all_patterns()
    reduction()
