"""Finite tests for Two levels of zero-error queries. Python standard library."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import isqrt

SKIP = -1


def bits(n):
    return product((0, 1), repeat=n)


def legal(outcomes, b):
    """The equally likely outcomes use SKIP for an inconclusive trial."""
    return b in outcomes or 2 * outcomes.count(1 - b) < len(outcomes)


def run(tree, x):
    while isinstance(tree, tuple):
        tree = tree[1 + x[tree[0]]]
    return tree


def paths(tree, fixed=None):
    if fixed is None:
        fixed = {}
    if isinstance(tree, tuple):
        j = tree[0]
        for b in (0, 1):
            if fixed.get(j, b) == b:
                yield from paths(tree[1 + b], {**fixed, j: b})
    elif tree != SKIP:
        yield tree, fixed


def extends(x, p):
    return all(x[i] == b for i, b in p.items())


def delta(x, p):
    return frozenset(i for i, b in p.items() if x[i] != b)


def packing(records, x, b):
    rows = [(p, delta(x, p)) for color, p in records if color == b]
    assert all(d for _, d in rows)
    for k in range(min(len(rows), len(x)), -1, -1):
        for batch in combinations(rows, k):
            if len(set().union(*(d for _, d in batch))) == sum(len(d) for _, d in batch):
                return batch
    raise AssertionError("The empty family should be available")


def describe(trees, x, k):
    records = [row for tree in trees for row in paths(tree)]
    for b, p in records:
        if extends(x, p):
            return b, "path", p, []
    batches = [packing(records, x, b) for b in (0, 1)]
    b = int(len(batches[1]) > len(batches[0]))
    if len(batches[b]) >= k:
        rows = batches[b][:k]
        cover = set().union(*(set(p) for p, _ in rows))
        return b, "alternatives", {i: x[i] for i in cover}, rows
    cover = set().union(*(d for batch in batches for _, d in batch))
    return b, "silence", {i: x[i] for i in cover}, []


def check_descriptions():
    counts = Counter()
    leaves = (SKIP, 0, 1)
    one = [(i, a, b) for i in range(3) for a, b in product(leaves, repeat=2)]
    # Add trees with a data-dependent second probe and repeated addresses.
    adaptive = [(i, (j, SKIP, b), (k, 1 - b, SKIP))
                for i, j, k in product(range(3), repeat=3) for b in (0, 1)]
    tests = list(combinations_with_replacement(one, 2))
    tests.extend(product(adaptive, one))
    cube = list(bits(3))
    for trees in tests:
        values = {x: [run(t, x) for t in trees] for x in cube}
        for x in cube:
            b, kind, u, batch = describe(trees, x, 2)
            large, _, _, _ = describe(trees, x, 4)
            assert b == large and legal(values[x], b)
            assert extends(x, u) and len(u) <= 2 * 2 * 2
            counts[kind] += 1
            for other in cube:
                if not extends(other, u):
                    continue
                if kind == "path":
                    assert b in values[other]
                elif kind == "silence":
                    assert set(values[other]) == {SKIP}
                else:
                    (p, d), (r, e) = batch
                    assert d and e and d.isdisjoint(e)
                    for path, diff in ((p, d), (r, e)):
                        y = tuple(v ^ int(i in diff) for i, v in enumerate(other))
                        assert extends(y, path) and b in values[y]
    assert all(counts[c] for c in ("path", "silence", "alternatives"))
    print("Lower descriptions:", len(tests), "tests,", dict(sorted(counts.items())))


def check_first_difference():
    # A correlated distribution of changes. Each outcome is equally likely.
    cube = list(bits(3))
    trees = [(i, (j, a, b), (k, c, d))
             for i, j, k in product(range(3), repeat=3)
             for a, b, c, d in product((SKIP, 0, 1), repeat=4)]
    pairs = 0
    tight = False
    for x in cube:
        for edits in ((1, 2, 4), (0, 0, 3, 5, 6), (0, 1, 6, 0, 0)):
            ys = [tuple(bit ^ ((mask >> i) & 1) for i, bit in enumerate(x))
                  for mask in edits]
            touches = max(sum(y[i] != x[i] for y in ys) for i in range(3))
            for tree in trees:
                changed = sum(run(tree, x) != run(tree, y) for y in ys)
                assert changed <= 2 * touches
                tight |= changed == 2 * touches < len(ys)
                pairs += 1
    assert tight
    print("Adaptive first-difference bounds:", pairs, "including equality")


def check_upper_covers():
    """Include provisional replies in the pairs on which silence is tested."""
    # Three raw bits and one lower reply. At 001, reply one has a
    # description using the first two bits but is illegal until a flip.
    lower = ((0, SKIP, 1), (1, SKIP, 1),
             (0, SKIP, 0), (1, SKIP, 0)) + ((2, SKIP, 0),) * 4
    assert not legal([run(t, (0, 0, 1)) for t in lower], 1)
    # Use a sufficient subfamily of descriptions for all sixteen pairs.
    pairs = []
    support = {0: [], 1: []}
    for raw in bits(3):
        for b in (0, 1):
            proof = [p for tree in lower[:4] for value, p in paths(tree) if value == b]
            use = [p for p in proof if extends(raw, p)]
            if not use:
                d, e = (delta(raw, p) for p in proof)
                assert d and e and d.isdisjoint(e)
                use = [{0: 0, 1: 0}]
            for u in use:
                if u not in support[b]:
                    support[b].append(u)
            pairs.append(raw + (b,))
    ref = (0, 0, 0, 1)
    stats = Counter()
    for i, j, k in product(range(4), repeat=3):
        for a, b, c, d in product((SKIP, 0, 1), repeat=4):
            test = (i, (j, a, b), (k, c, d))
            if run(test, ref) != SKIP:
                continue
            records = []
            for value, p in paths(test):
                if 3 not in p:
                    records.append((value, p))
                    continue
                for u in support[p[3]]:
                    if all(p.get(pos, bit) == bit for pos, bit in u.items()):
                        records.append((value, {**p, **u}))
            families = [packing(records, ref, b) for b in (0, 1)]
            if max(map(len, families)) >= 2:
                stats["alternatives"] += 1
                continue
            union = set().union(*(s for batch in families for _, s in batch))
            for x in pairs:
                if all(x[u] == ref[u] for u in union):
                    assert run(test, x) == SKIP
            stats["covers"] += 1
    assert min(stats["covers"], stats["alternatives"]) > 0
    print("Upper records:", dict(sorted(stats.items())))


def lower_result(tau, a, b):
    # Half the probability on the exterior variable, one quarter per block.
    return ([0 if tau else SKIP] * 8
            + [1 if v else SKIP for v in a]
            + [0 if v else SKIP for v in b] * 2)


def upper_results(g, h, y):
    return ([1 if g[i] and not y[i] else SKIP for i in range(3)],
            [1 if h[i] and not g[i] and not y[i] else SKIP for i in range(3)],
            [1 if not y[0] else SKIP], [y[3]])


def check_nested():
    # K=2, L=3, R=4. Reference x=0, y=1111, z=1101.
    # This small example has collisions. It does not use the theorem's scales.
    zero_a, zero_b = (0,) * 4, (0,) * 2
    assert legal(lower_result(0, zero_a, zero_b), 1)
    assert not legal(lower_result(1, zero_a, zero_b), 1)
    assert all(legal(v, b) for v, b in zip(
        upper_results((0,) * 3, (0,) * 3, (1,) * 4), (1, 1, 0, 1)))
    # An intermediate packing of size three has K alternatives but no R.
    middle = ((0, SKIP, 1), (1, SKIP, 1), (2, SKIP, 1))
    assert describe(middle, (0,) * 3, 2)[:2] == (1, "alternatives")
    assert describe(middle, (0,) * 3, 4)[:2] == (1, "silence")

    stats = Counter()
    for tau in bits(4):
        local = Counter()
        for i, j in product(range(3), repeat=2):
            # Upper path i requires g_i=1. Path j requires g_j=0 and h_j=1.
            if i == j:
                local["conflict"] += 4 ** 4 * 2 ** 2
                continue
            g = [int(u == i) for u in range(3)]
            h = [int(u == j) for u in range(3)]
            for rs in product(range(4), repeat=4):
                for ks in product(range(2), repeat=2):
                    small = {i: ks[0], j: ks[1]}
                    y = []
                    for u in range(4):
                        a = tuple(int(v == rs[u]) for v in range(4))
                        b = tuple(int(v == small.get(u)) for v in range(2))
                        outcomes = lower_result(tau[u], a, b)
                        reply = int(u not in small)
                        assert legal(outcomes, reply)
                        y.append(reply)
                    results = upper_results(g, h, y)
                    valid = [legal(v, b) for v, b in zip(results, (1, 1, 0, 1))]
                    assert valid[0] and valid[1] and valid[3]
                    assert valid[2] == (0 not in small)
                    local["success" if all(valid) else "lost silence"] += 1
        assert local == {"conflict": 3072, "lost silence": 4096, "success": 2048}
        stats.update(local)
    print("Nested example: all 16 exteriors,", dict(sorted(stats.items())))


def check_sizes():
    for q, t in product((1, 2, 7, 100, 10**5), repeat=2):
        m = 64 * (q + 1) * (t + 1)
        k, ell, r = m**6, m**16, m**36
        w = t * (1 + 2 * k * t)
        h = q * (1 + 2 * ell * w)
        assert w <= m**9 and h <= m**27
        assert h * (1 + 2 * k * t + 2 * r * t) <= m**70
        # Exact rational bounds with common denominator R.
        gamma = q * t * (r // k) + h
        delta_num = q * (r // ell) + gamma
        eta = q * (r // ell) + 2 * t * delta_num
        assert q*q*w*(r // ell) + 2*q*t*gamma + (q + 3*q*t)*eta < r
    for degree in (1, 3, 10, 100):
        n = 16
        while True:
            s = n**degree
            bound = (64 * (s + 1)**2)**70 + n + 1
            if bound.bit_length() <= isqrt(n):
                break
            n *= 2
        assert isqrt(n) <= n - 1
    print("Exact size and probability inequalities: 25 pairs and 4 stage clocks")


if __name__ == "__main__":
    check_descriptions()
    check_first_difference()
    check_upper_covers()
    check_nested()
    check_sizes()
