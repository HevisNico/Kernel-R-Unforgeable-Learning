"""Finite controls for shared conjunctions. Python 3.12, standard library."""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

from check_indicator_support import G
from check_parity_repair import e, fold, h, h2, mul


def powerset(xs):
    xs = tuple(xs)
    for k in range(len(xs)+1):
        for subset in combinations(xs, k):
            yield frozenset(subset)


def closures():
    # The first row enters the closure of the second. Its other six
    # positions meet two further rows in only two slots each.
    rows = [tuple(range(9)), (0, 1, 2, *range(9, 15)),
            (3, 4, *range(15, 22)), (6, 7, *range(22, 29))]
    sets = list(powerset(range(4)))
    pos = {a: set(x for i in a for x in rows[i]) for a in sets}
    assert all(8*len(pos[a]) > 49*len(a) for a in sets if a)
    close = {}
    for a in sets:
        values = {j: 6*len(j)-len(pos[j]-pos[a]) for j in sets}
        best = max(values.values())
        c = frozenset().union(*(j for j in sets if values[j] == best))
        assert values[c] == best and a <= c and len(c) <= 24*len(a)
        for j in sets:
            if j and not j & c:
                assert len(pos[j]-pos[c]) > 6*len(j)
        close[a] = c
    assert 0 in close[frozenset({1})]
    for a, b in product(sets, repeat=2):
        if pos[b] <= pos[close[a]]:
            assert close[b] <= close[a]

    count = 0
    for family in powerset(sets):
        if not family:
            continue
        c = max((close[a] for a in family), key=lambda x: (len(x), sorted(x)))
        active = {a for a in family if close[a] == c}
        selected = frozenset()
        reserved = set()
        while close[selected] != c:
            k = close[selected]
            candidates = set.union(set(), *active)-k
            hits = Counter(x for i in candidates for x in rows[i] if x not in pos[k])
            for i in sorted(candidates):
                private = [x for x in rows[i] if hits[x] == 1]
                if len(private) >= 3:
                    break
            assert len(private) >= 3
            reserved.update(private[:3])
            selected |= {i}
            active = {a for a in active if i in a}
        assert active == {a for a in family if reserved <= pos[a]}
        assert len(reserved) == 3*len(selected)
        assert 8*len(reserved) >= max(map(len, family))
        count += 1
    print("Support families", count, "closures", len(set(close.values())))


def tree(order, balanced):
    if len(order) == 1:
        return [frozenset(order)]
    cut = len(order)//2 if balanced else 1
    return [frozenset(order)] + tree(order[:cut], balanced) + tree(order[cut:], balanced)


def screens(rng):
    # Nesting inside each tree, arbitrary overlap across trees.
    trees = [tree(rng.sample(range(10), 10), j % 2 == 0) for j in range(3)]
    p, u = 2, 2
    checks = chains = 0
    for k in powerset(range(10)):
        f = set()
        for nodes in trees:
            heavy = [j for j in nodes if len(j & k) > u]
            minima = [j for j in heavy if not any(t < j for t in heavy)]
            assert len(minima)*(u+1) <= len(k)
            covered = set()
            for a in minima:
                path = sorted((j for j in heavy if a <= j), key=len)
                assert all(x < y for x, y in zip(path, path[1:]))
                covered.update(path)
                path_order = []
                for j in path:
                    path_order += sorted(j-k-set(path_order))
                f.update(path_order[:p])
                chains += 1
            assert covered == set(heavy)
        assert not f & k and len(f) <= len(trees)*p*(len(k)//(u+1))
        for nodes in trees:
            for j in nodes:
                if len(j & k) > u:
                    assert len(j & f) >= min(p, len(j-k))
                    checks += 1
    print("Screen chains", chains, "heavy incidences", checks)


def conditional_rows():
    # The external pair shares a letter. For any fixed internal state
    # and shared letter the two private slots give a bijection.
    count = 0
    for a, b in product((e, h, h2), repeat=2):
        shared = mul(a, b)
        left = [fold([a, e, shared, h, x, b, e, h2, a]) for x in G]
        right = [fold([b, y, a, h2, shared, e, h, b, e]) for y in G]
        assert set(product(left, right)) == set(product(G, G))
        count += len(G)**2
    # Reuse the same free letters over all corners. F depends only on
    # the fixed coordinate a, hence its conditioning event is common.
    control = [x for x in G if fold([h]*4 + [x] + [e]*4) == h]
    assert len(control) == 1
    for v in product((e, h), repeat=4):
        assert {fold([*v, control[0], e, y, e, h]) for y in G} == set(G)
    print("Ordered product pairs", count, "conditioned corners", 16)


def derivatives(rng):
    # Small analogue of thinning. All full differences below have parity 1.
    n, r = 9, 3
    total = rescued = 0
    for _ in range(128):
        f = [rng.randrange(2) for _ in range(1 << n)]
        f[-1] ^= 1 ^ (sum(f) % 2)
        forbidden = [set(rng.sample(range(n), 4)) for _ in range(7)]
        excluded = set(rng.sample(range(n), 1))
        pool = set(range(n))-excluded
        assert sum(comb(len(t & pool), r) for t in forbidden) < comb(len(pool), r)
        for probe in combinations(sorted(pool), r):
            if any(set(probe) <= t for t in forbidden):
                continue
            mask = sum(1 << i for i in probe)
            parts = Counter()
            for x, value in enumerate(f):
                parts[x & ~mask] += value
            assert sum(k % 2 for k in parts.values()) % 2 == 1
            rescued += (parts[0] % 2 == 0)
            total += 1
    assert rescued > 0
    print("Thinned differences", total, "requiring nonzero background", rescued)


def anchors(rng):
    # A finite ternary alphabet. A tensor index is the evaluation point
    # on its support, with the anchor elsewhere.
    n, bound, d = 5, 3, 2
    words = list(product(range(3), repeat=n))
    cases = good = 0
    for _ in range(160):
        anchor = rng.choice(words)
        short = frozenset(rng.sample(range(n), 3))
        other = rng.choice(sorted(set(range(n))-short))
        # On short, the pair of terms cancels at the anchor of the fourth
        # row. The wider term can contribute off that restriction.
        terms = [{i: (anchor[i]+1) % 3 for i in short}]
        terms[0][min(short)] = anchor[min(short)]
        terms.append(dict(terms[0]) | {other: (anchor[other]+2) % 3})
        terms.append({rng.randrange(n): rng.randrange(3)})
        for _ in range(3):
            j = rng.choice(sorted(set(range(n))-short))
            terms.append({i: anchor[i] if i == j else rng.randrange(3)
                          for i in range(n)})

        def evaluate(z):
            return sum(all(z[i] != b for i, b in t.items()) for t in terms) % 2

        def support(z):
            return frozenset(i for i in range(n) if z[i] != anchor[i])

        coeffs = {z: evaluate(z) for z in words}
        for i in range(n):
            for z in words:
                if z[i] != anchor[i]:
                    coeffs[z] ^= coeffs[z[:i]+(anchor[i],)+z[i+1:]]
        small = [frozenset(t) for t in terms if len(t) <= bound]
        assert all(not v or len(support(z)) < d or not any(support(z) <= t for t in small)
                   for z, v in coeffs.items())
        for z in words:
            cases += 1
            if not all(any(z[i] == anchor[i] == b for i, b in t.items())
                       for t in terms if len(t) > bound):
                continue
            ans = 0
            for part in powerset(support(z)):
                if len(part) < d:
                    ans ^= coeffs[tuple(z[i] if i in part else anchor[i] for i in range(n))]
            assert ans == evaluate(z)
            good += 1
    assert 0 < good < cases
    # Neither endpoint passes, but their hybrid (0,0) does.
    a, z = (0, 1), (1, 0)
    test = lambda word: int(word == (0, 0))
    assert not test(a) and not test(z) and test((a[0], z[1]))
    print("Anchored pairs", cases, "common rejections", good)


def crossing():
    # Core times a parity of new rows. Screening the displayed supports
    # requires every one of the new rows even with cutoff one.
    core = set(range(16))
    supports = [core | {i} for i in range(16, 40)]
    assert len(set.union(*(a-core for a in supports))) == 24
    assert all(not a <= b for a, b in combinations(supports, 2))
    for k in range(25):
        for value in (0, 1):
            flags = [int(j < k) for j in range(24)]
            assert sum(value & v for v in flags) % 2 == (value & (sum(flags) % 2))
    print("Incomparable extensions", len(supports), "core-parity cases", 50)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    random = Random(610061)
    closures()
    screens(random)
    conditional_rows()
    derivatives(random)
    anchors(random)
    crossing()
