"""Fixed sets of one-hot inputs and their two eligible completions. Python 3.12."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from random import Random

from check_parity_repair import e, h, h2, fold, generated, mul


def even(p):
    return sum(a > b for i, a in enumerate(p) for b in p[i+1:]) % 2 == 0


G = tuple(p for p in permutations(range(5)) if even(p))
THREES = tuple(p for p in G if p != e and fold([p]*3) == e)
INVERSE = {a: next(b for b in G if mul(a, b) == e) for a in G}
PARTNERS = {a: tuple(b for b in G if generated(a, b) == 60) for a in THREES}


def group_checks():
    assert len(G) == 60 and len(THREES) == 20
    assert {len(s) for s in PARTNERS.values()} == {36}
    # Enumerate all subgroups containing the chosen 3-cycle by adjoining generators.
    groups = {frozenset((e, h, h2))}
    pending = list(groups)
    while pending:
        subgroup = pending.pop()
        for g in G:
            if g in subgroup:
                continue
            generators = subgroup | {g}
            closure = {e}
            stack = [e]
            while stack:
                a = stack.pop()
                for b in generators:
                    c = mul(a, b)
                    if c not in closure:
                        closure.add(c)
                        stack.append(c)
            new = frozenset(closure)
            if new not in groups:
                groups.add(new)
                pending.append(new)
    assert sorted(map(len, groups)) == [3, 6, 12, 12, 60]
    print("Order-three shifts 20, generating partners 36, subgroup orders 3 6 12 12 60")


def limits(n):
    return (n+119)//120, (n+53999)//54000


def eligible(word):
    n = len(word)
    a, k = limits(n)
    counts = Counter(word)
    return (a <= counts[e] <= n//30 and
            generated(*(g for g in G if counts[g] >= k)) == 60)


def baseline(n, a, shift):
    x = [e]*a + [mul(shift, shift)]*a + [shift]*(n-2*a)
    y = [mul(g, shift) for g in x]
    return x, y


def value(row, word):
    return fold(word[v] for v in row)


def read(tests, word):
    # Within each ordered row at most one queried indicator can be true.
    result = []
    for row, labels in tests:
        b = value(row, word)
        result.append(b if b in labels else None)
    return result


def incidence(tests):
    around = defaultdict(list)
    for row, labels in tests:
        assert len(row) == len(set(row)) == 9
        assert e not in labels and len(set(labels)) == len(labels)
        for j, v in enumerate(row):
            around[v].append((row, j, labels))
    return around


def forbidden(word, incident):
    bad = set()
    for row, j, labels in incident:
        a = INVERSE[value(row[:j], word)]
        b = INVERSE[value(row[j+1:], word)]
        bad.update(mul(mul(a, t), b) for t in labels)
    return bad


def repair(n, tests, sites=None):
    _, k = limits(n)
    count = 57*(k-1)+10
    around = incidence(tests)
    if sites is None:
        sites = [v for v in range(1, n)
                 if sum(len(labels) for _, _, labels in around.get(v, ())) < 48][:count]
    assert len(set(sites)) == len(sites) == count and 0 not in sites
    last = defaultdict(list)
    later = set()
    for v in reversed(sites):
        for row, j, labels in around.get(v, ()):
            if not later.intersection(row):
                last[v].append((row, j, labels))
        assert sum(len(tags) for _, _, tags in last[v]) < 48
        later.add(v)
    x, y = baseline(n, n//60, h)
    assert read(tests, x) == read(tests, y)
    for word in (x, y):
        used = Counter()
        for v in sites:
            bad = forbidden(word, last[v])
            assert len(bad) <= 47
            choices = [g for g in G if g not in bad and g not in (e, h, h2)]
            selected = next((g for g in choices if used[g] < k), choices[0])
            word[v] = selected
            used[selected] += 1
        assert sum(used[g] >= k for g in used) >= 10
        assert min(Counter(word)[g] for g in (e, h, h2)) >= k
        assert eligible(word)
    assert x[0] == e and y[0] != e
    assert read(tests, x) == read(tests, y)
    return count


def near_boundary(n):
    _, k = limits(n)
    count = 57*(k-1)+10
    # Put the pivot in the high-degree part. Only the repair sites have degree < 48.
    high = [0] + list(range(count+1, n))
    rng = Random(n)
    tags = list(G[1:])
    tests = []
    for i in range(0, len(high), 9):
        row = tuple(high[j % len(high)] for j in range(i, i+9))
        tests.append((row, set(rng.sample(tags, 48))))
    # Consecutive windows with wraparound. Every site is touched 45 times.
    for i in range(count):
        row = tuple(1+(i+j) % count for j in range(9))
        tests.append((row, set(rng.sample(tags, 5))))
    assert repair(n, tests) == count
    print(f"Overlapping repair n={n}, k={k}, sites={count}, indicators={sum(len(t) for _, t in tests)}")


def supports():
    rng = Random(749)
    n = 3600
    for _ in range(12):
        tests = [(tuple(rng.sample(range(48), 9)), set(rng.sample(G[1:], 3)))
                 for _ in range(25)]
        repair(n, tests)
    # A row touching nine repair sites with 47 labels tests the last update.
    for j in range(9):
        row = list(range(1, 10))
        row[j], row[-1] = row[-1], row[j]
        tests = [(tuple(row), set(rng.sample(G[1:], 47)))]
        repair(n, tests)
    print("Random supports 12, all 9 last positions at degree 47 checked")
    # Position 1 has 423 queries but is never the last changed position.
    tests = [((1, v, *range(11, 18)), set(rng.sample(G[1:], 47))) for v in range(2, 11)]
    assert repair(n, tests, list(range(1, 11))) == 10
    print("Ordered repair passed with 423 indicators at the first changed position")
    near_boundary(3600)
    near_boundary(54060)
    near_boundary(108060)


def restrictions(n, tests):
    a, k = limits(n)
    v0 = 2*a+k
    size = n-v0
    q = sum(len(tags) for _, tags in tests)
    assert 10*size > 7*q
    around = incidence(tests)
    degree = {v: sum(len(tags) for _, _, tags in around.get(v, ())) for v in range(v0, n)}
    weight = {v: Fraction(1, 1+8*d) for v, d in degree.items()}
    lower = Fraction(size*(10*size-7*q), 10*(size+72*q))
    # Pick a common shift minimizing the weight lost to already-true indicators.
    best = None
    for shift in THREES:
        x, y = baseline(n, a, shift)
        hits = {v for row, labels in tests if value(row, x) in labels
                for v in row if v >= v0}
        cost = sum(weight[v] for v in hits)
        if best is None or cost < best[0]:
            best = cost, shift, hits
    cost, shift, hits = best
    assert 20*cost <= sum(degree[v]*w for v, w in weight.items())
    x, y = baseline(n, a, shift)
    answer = read(tests, x)
    assert answer == read(tests, y)
    sizes = []
    rng = Random(n)
    for word in (x, y):
        candidates = set(degree) - hits
        veto = {v: forbidden(word, around.get(v, ())) for v in candidates}
        losses = Counter()
        for v in candidates:
            for g in veto[v]:
                losses[g] += weight[v]
        b = min(PARTNERS[shift], key=lambda g: losses[g])
        keep = {v for v in candidates if b not in veto[v]}
        assert sum(weight[v] for v in keep) >= lower

        independent = []
        for v in sorted(keep, key=lambda t: (degree[t], t)):
            if v in keep:
                independent.append(v)
                keep.remove(v)
                for row, _, _ in around.get(v, ()):
                    keep.difference_update(row)
        assert len(independent) >= lower
        active = set(independent)
        assert all(len(active.intersection(row)) <= 1 for row, _ in tests)
        for v in independent:
            assert b not in veto[v]
        sizes.append(len(independent))
        for t in (0, k, len(active)//2, len(active)):
            copy = word[:]
            for v in rng.sample(independent, t):
                copy[v] = b
            assert read(tests, copy) == answer
            if t >= k:
                assert eligible(copy)
                assert (copy[0] == e) == (word is x)
    assert x[0] == e and y[0] != e
    print(f"Frozen indicators {q}, switch counts {sizes}, common lower bound {int(lower)}")


def advice():
    rng = Random(5571)
    n = 3600
    # Uniformly spread queries and heavily overlapping queries.
    tests = [(tuple((i+13*j) % n for j in range(9)), {rng.choice(G[1:])}) for i in range(n)]
    restrictions(n, tests)
    tests = [(tuple(rng.sample(range(n), 9)), set(rng.sample(G[1:], 9))) for _ in range(n//9)]
    restrictions(n, tests)
    restrictions(54060, tests)
    r = Fraction(98, 100)
    assert (r*(r-Fraction(7, 10))/(r+72)-Fraction(1, 54000))/9 > Fraction(1, 2500)
    # A nonzero function supported below weight k has degree >= m-k+1.
    checked = 0
    for m in range(1, 5):
        for bits in range(1, 1 << (1 << m)):
            top = max(s.bit_count() for s in range(1 << m) if bits >> s & 1)
            coeff = bits
            for j in range(m):
                for v in range(1 << m):
                    if v >> j & 1 and coeff >> (v ^ (1 << j)) & 1:
                        coeff ^= 1 << v
            deg = max(s.bit_count() for s in range(1 << m) if coeff >> s & 1)
            assert deg >= m-top
            checked += 1
    print("Nonzero Boolean tables through four switches", checked)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    group_checks()
    supports()
    advice()
