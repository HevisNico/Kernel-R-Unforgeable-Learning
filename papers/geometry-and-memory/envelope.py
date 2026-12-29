"""Exact finite checks of a weighted upper bound for arbitrary pair channels.

Every edge has one fixed orientation. Within each observation cell, sum
the integer probability masses by the state at a target vertex, then take
the largest mass. Repeat for all targets. The graph-only cut is only one
admissible attack. Giving its partition to a Bayes reader bounds the
worst-case value from above. This program does not solve a minimax LP.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import prod
from typing import NamedTuple


class Channel(NamedTuple):
    name: str
    prior: tuple
    # Row (x,z) lists equally likely output symbols. Repetitions are allowed.
    rows: tuple


def deterministic(name, prior, mapping):
    return Channel(name, prior, tuple((mapping(x, z),)
                                     for x, z in product(range(len(prior)), repeat=2)))


CHANNELS = (
    deterministic('constant', (1, 2), lambda x, z: 0),
    deterministic('tail only', (1, 2), lambda x, z: x),
    deterministic('binary difference', (1, 1), lambda x, z: x ^ z),
    # Every integer sum selects a partial one-to-one matching of the inputs.
    deterministic('partial matching', (1, 1), lambda x, z: x + z),
    deterministic('sum mod 3', (1, 1, 1), lambda x, z: (x + z) % 3),
    # Only the low bit of each state participates in a report.
    deterministic('hidden bit', (1, 1, 1, 1), lambda x, z: (x ^ z) & 1),
    Channel('erased difference', (1, 1), ((0, 2), (1, 2), (1, 2), (0, 2))),
)


def vertices(mask):
    return tuple(i for i in range(mask.bit_length()) if mask & (1 << i))


def inside(edges, mask):
    return tuple((u, v) for u, v in edges if (mask >> u) & (mask >> v) & 1)


def crossing(edges, a, b):
    return sum(((1 << u) & a != 0 and (1 << v) & b != 0) or
               ((1 << v) & a != 0 and (1 << u) & b != 0) for u, v in edges)


def ball(edges, universe, v, radius):
    reached = 1 << v
    for _ in range(radius):
        old = reached
        for u, w in edges:
            pair = (1 << u) | (1 << w)
            if pair & old:
                reached |= pair & universe
        if reached == old:
            break
    return reached


def geometry(n, edges, a, K):
    """Enumerate all witnesses and produce one deterministic peeling."""
    all_sets = range(1 << n)
    small = [s for s in all_sets if 0 < s.bit_count() <= K]

    def violates(universe, s):
        return (s & universe == s and
                crossing(edges, s, universe ^ s) < a * s.bit_count())

    witnesses = [u for u in all_sets if not any(violates(u, s) for s in small)]
    connected = [s for s in small if ball(edges, s, vertices(s)[0], K) == s]
    rest, pieces = (1 << n)-1, []
    while True:
        picked = next((s for s in connected if violates(rest, s)), None)
        if picked is None:
            break
        pieces.append(picked)
        rest ^= picked
    assert rest in witnesses
    # Crossing reports are replaced by the same known, fixed symbol.
    # Dropping these coordinates gives exactly the same observation cells.
    keep = tuple(sorted(e for part in pieces + [rest] for e in inside(edges, part)))
    cuts = len(edges) - len(keep)
    assert cuts <= a*n
    return tuple(witnesses), rest, pieces, keep, cuts


@lru_cache(maxsize=None)
def bayes(n, edges, channel, beta):
    """Return exact per-site normalized scores after integrating over pin masks."""
    q = len(channel.prior)
    assert min(channel.prior) > 0 and len(channel.rows) == q*q
    d = len(channel.rows[0])
    assert d and all(len(row) == d for row in channel.rows)
    hidden = []
    for x in product(range(q), repeat=n):
        mass = prod(channel.prior[s] for s in x)
        supports = [channel.rows[q*x[i]+x[j]] for i, j in edges]
        for word in product(*supports):
            hidden.append((x, word, mass))
    numerators = [0]*n
    total = sum(channel.prior)**n * d**len(edges) * beta.denominator**n
    checked = 0
    for mask in range(1 << n) if beta else (0,):
        pins = vertices(mask)
        weight = (beta.numerator**len(pins) *
                  (beta.denominator-beta.numerator)**(n-len(pins)))
        cells = defaultdict(lambda: [[0]*q for _ in range(n)])
        for x, word, mass in hidden:
            counts = cells[word, tuple(x[v] for v in pins)]
            for v, label in enumerate(x):
                counts[v][label] += mass
        for counts in cells.values():
            checked += weight * sum(counts[0])
            for v in range(n):
                numerators[v] += weight * max(counts[v])
    assert checked == total
    baseline = F(max(channel.prior), sum(channel.prior))
    scores = tuple((F(m, total)-baseline)/(1-baseline) for m in numerators)
    assert all(0 <= score <= 1 for score in scores)
    return scores


def mean(values):
    return sum(values, F(0))/len(values)


def verify(n, edges, channel, delta, K, beta, geom):
    witnesses, survivors, pieces, keep, cuts = geom
    all_sites = (1 << n)-1
    sites = range(n)
    # Restrict only the observed reports. Hidden states outside a ball
    # are still integrated out when evaluating its centre's posterior.
    local = [tuple(bayes(n, inside(edges, ball(edges, all_sites, i, r)),
                         channel, F(0))[i] for i in sites)
             for r in range(K+1)]
    assert all(l <= h for lo, hi in zip(local, local[1:]) for l, h in zip(lo, hi))

    def envelope(row):
        return max((u.bit_count() + sum((row[v] for v in vertices(all_sites ^ u)),
                                         F(0)))/n for u in witnesses)

    attacked = bayes(n, keep, channel, beta)
    no_pins = bayes(n, keep, channel, F(0))
    honest = bayes(n, edges, channel, beta)
    assert all(l <= h for l, h in zip(attacked, honest))
    for part in pieces:
        hit = 1-(1-beta)**part.bit_count()
        for v in vertices(part):
            assert no_pins[v] <= local[part.bit_count()-1][v]
            assert attacked[v] <= hit + (1-hit)*no_pins[v]
    M = tuple(map(envelope, local))
    s = F(max(u.bit_count() for u in witnesses), n)
    assert s == M[0] and all(x <= y for x, y in zip(M, M[1:]))
    # A small strengthening uses the exact hit probability and radius K-1.
    hit_K = 1-(1-beta)**K
    sharp = M[K-1] + hit_K * (1-M[K-1])
    assert mean(attacked) <= sharp
    for R in range(K+1):
        gap = mean(local[K])-mean(local[R])
        assert M[K] <= M[R] + gap
        assert sharp <= M[R] + gap + K*beta
    if channel.name == 'constant':
        assert all(t == beta for t in attacked)
    if channel.name == 'hidden bit':
        assert all(t <= (1+2*beta)/3 for t in attacked)
    return (cuts, survivors.bit_count(), s, M[1], mean(local[K])-mean(local[1]),
            mean(attacked), sharp, M[1]+mean(local[K])-mean(local[1])+K*beta)


def examples():
    # All labelled simple graphs up to order four, oriented by increasing label.
    for n in range(1, 5):
        pairs = tuple(combinations(range(n), 2))
        for idx in range(1 << len(pairs)):
            yield '', n, tuple(pairs[k] for k in vertices(idx))
    yield 'triangle with a tail', 5, ((0, 1), (0, 2), (1, 2), (2, 3), (3, 4))
    yield 'directed pentagon', 5, ((0, 1), (1, 2), (2, 3), (3, 4), (4, 0))
    yield 'fork', 5, ((1, 0), (1, 2), (3, 2), (3, 4))


def main():
    beta = F(1, 32)
    count = graphs = checks = active = weighted = corrected = 0
    print('Exact posterior enumeration. Pin probability 1/32.')
    print('Triangle with a tail, delta=3/5, K=2, R=1. One cut, three survivors.')
    fields = ('s', 'M_R', 'gap', 'cut MAP', 'sharp', 'bound')
    print(f'{"Channel":18s}' + ''.join(f'{x:>14s}' for x in fields))
    for name, n, edges in examples():
        graphs += 1
        for a, K in ((F(1, 3), 2), (F(3, 5), 2), (F(3, 4), 3)):
            geom = geometry(n, edges, a, K)
            for channel in CHANNELS:
                row = verify(n, edges, channel, a, K, beta, geom)
                cuts, survive, s, env, gap, cut_map, sharp, bound = row
                if name == 'triangle with a tail' and a == F(3, 5):
                    assert cuts == 1 and survive == 3
                    print(f'{channel.name:18s}' + ''.join(f'{str(x):>14s}' for x in row[2:]))
                count += 1
                checks += K+1
                active += bool(cuts)
                weighted += env > s
                corrected += gap > 0
    assert active and weighted and corrected
    print(f'{graphs} graphs, {len(CHANNELS)} channels, 3 peeling settings, {count} cases.')
    print(f'{active} cases with a cut, {weighted} with M_1 > s, {corrected} with a positive gap at R=1.')
    print(f'All {checks} radius comparisons passed, including R=0 and R=K.')
    print('Cut MAP is the Bayes score for the fixed attack. Bounds are not clipped at one.')
    # The complete odd cycle determines all labels from sums modulo three.
    # A radius-one ball is a path and has no advantage for a uniform prior.
    # There is no witness at K=5 and no modification fits this budget.
    edges = tuple((v, (v+1) % 5) for v in range(5))
    a, K = F(1, 10), 5
    channel = next(c for c in CHANNELS if c.name == 'sum mod 3')
    row = verify(5, edges, channel, a, K, beta, geometry(5, edges, a, K))
    cuts, survive, s, env, gap, cut_map, sharp, bound = row
    assert (cuts, survive, s, env, gap, cut_map, sharp) == (0, 0, 0, 0, 1, 1, 1)
    assert env + K*beta < cut_map
    print('Extra control on a pentagon with sums modulo three, delta=1/10, K=5.')
    print('At R=1 the bound without the radius correction would give 5/32, but the score is 1.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    main()
