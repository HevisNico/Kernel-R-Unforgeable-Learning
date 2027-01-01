"""Finite checks for the uniform-shuffle example. Run python3 shuffle_check.py."""
from collections import Counter
from itertools import combinations, product
from math import comb, prod

# 0 marks the zero input. All other identifiers have labels in {-1, +1}.
# The private coefficient c = b^2/2 is represented by q = 4c.
SCALES = (3, 4, 6)
# q = 4c. Test all candidate roots and each complementary interval of c > 0.
GRID = (1, 2, 3, 4, 6, 8, 12)


def train(y, order):
    """Integer SGD. Final score at i, multiplied by 16, is base + q * slope[i]."""
    u = 0  # four times the shared weight
    slope = [0] * len(y)
    for j in range(0, len(order), 2):
        group = order[j:j + 2]
        multiplier = 2 if len(group) == 1 else 1
        for i in group:
            if y[i]:
                slope[i] = multiplier * (4 * y[i] - u)
        change = sum(slope[i] for i in group)
        assert change % 2 == 0
        u += change // 2
    return 4 * u, slope


def windows(y, a):
    """Yield the first position of each qualifying third pair, in stream order."""
    for j in range(2 * (y.index(0) // 2 + 1), len(y) - 7, 2):
        if (y[j] == y[j+1] == -a and y[j+2] == -y[j+3]
                and y[j+4] == y[j+5] == a):
            yield j + 4


def exhaustive():
    total = mixed = tied = matches = 0
    for m in range(2, 10):
        ids = tuple(range(2 * m))
        start, previous = total, mixed
        for z in ids:
            retained = ids[:z] + ids[z+1:]
            for positive in combinations(retained, m):
                y = [-1] * len(ids)
                y[z] = 0
                for i in positive:
                    y[i] = 1
                total += 1
                A, p = train(y, ids)
                C, r = train(y, retained)
                t = y[retained[-1]]
                assert C == 16 * t
                if y[-2] * y[-1] == -1:
                    mixed += 1
                    assert A == 0
                    # min_i T(C_i-A_i) = 1 + c * worst / 4.
                    worst = min(t * (r[i] - p[i]) for i in retained)
                    assert worst >= -4 and 16 + 3 * worst >= 4
                    tied += worst == -4  # first zero at c=1, reversal above it
                a = -t
                for j in windows(y, a):
                    matches += 1
                    assert a * A in (-16, 0)
                    split = y[j-2] == -a
                    for q in SCALES:
                        old = tuple(a * (A + q*p[i]) for i in (j, j+1))
                        new = tuple(a * (C + q*r[i]) for i in (j, j+1))
                        assert old == (a * A + 4*q,) * 2
                        assert new == ((8*q - 16, -16) if split else (4*q - 16,) * 2)
        assert total - start == 2*m * comb(2*m - 1, m)
        assert (mixed - previous) * (2*m - 1) == (total - start) * (m - 1)
    assert (total, mixed, matches) == (571720, 268284, 33732)
    assert 0 < tied < mixed
    print(f"{total} strings, {mixed} mixed final pairs, {tied} mixed strings with a tie at c=1")
    print(f"{matches} matching windows checked for c=3/4, 1, 3/2")


def sign(x):
    return (x > 0) - (x < 0)


def local_scores(y, ids, A, p, runs):
    """Compare the local algorithm against every completion, row by row."""
    m, cut = len(y) // 2, y.index(0) // 2
    roots = set()
    for i in ids:
        j = i // 2
        active = sorted(h for h in {j-2, j-1, j, m-1} if h > cut)
        local = {}
        for bits in product((0, 1), repeat=len(active)):
            flips = dict(zip(active, bits))
            order = tuple(k ^ flips.get(k // 2, 0) for k in range(len(y)))
            C, r = train(y, tuple(k for k in order if y[k]))
            local[bits] = C, r[i]
            # An affine score with a positive root must vanish at a listed q.
            for target, base, slope, allowed in (
                ("class", C, r[i], (2, 4)), ("change", C-A, r[i]-p[i], (4, 8))
            ):
                if base * slope < 0:
                    assert any(base + q*slope == 0 for q in allowed)
                    roots.add((target, -base // slope))
        assert len(local) <= 16
        for flips, (C, r) in runs.items():
            assert local[tuple(flips[h] for h in active)] == (C, r[i])
    return roots


def sign_laws(y, ids, A, p, by_t):
    """Check all signs jointly and the projection using both window types."""
    mixed = y[-2] * y[-1] == -1
    starts = [j for a in (-1, 1) for j in windows(y, a)]
    k = len(starts)
    identified = set()
    for q in GRID:
        law = Counter()
        for t, runs in by_t.items():
            projection = Counter()
            for C, r in runs:
                signs = tuple(sign(C-A + q*(r[i]-p[i])) for i in range(len(y)))
                law[tuple(signs[i] for i in ids)] += 1
                row = tuple((signs[i], signs[i+1]) for i in starts)
                projection[row] += 1
            if mixed and q < 4:
                assert projection == {((t, t),) * k: len(runs)}
                continue
            # Verify each marginal and the joint factorization, even when two
            # qualifying windows of opposite types share a homogeneous pair.
            marginals = [Counter() for _ in range(k)]
            for row, count in projection.items():
                for j, pair in enumerate(row):
                    marginals[j][pair] += count
            for marginal in marginals:
                assert sorted(4*v for v in marginal.values()) == [len(runs)] * 2 + [2*len(runs)]
            assert len(projection) == 3**k
            for row, count in projection.items():
                assert count * len(runs)**k == len(runs) * prod(
                    marginal[pair] for marginal, pair in zip(marginals, row))
        identified.add(len(law) == 1)
        if mixed and q < 4:
            assert law == {(s,) * len(ids): 2**(len(y)//2 - 1) for s in (-1, 1)}
        else:
            assert max(law.values()) * 2**k <= sum(law.values())
    assert len(identified) == 1
    if mixed:
        assert identified == {False}
    elif 0 in y[-2:]:
        assert identified == {True}
    else:
        assert all(C == A for runs in by_t.values() for C, _ in runs)


def conditional(y):
    """Keep distinct IDs even within equal-label pairs. Enumerate all flips."""
    m = len(y) // 2
    assert y.count(0) == 1 and y.count(1) == m and y.count(-1) == m - 1
    ids = tuple(i for i in range(len(y)) if y[i])
    A, p = train(y, tuple(range(len(y))))
    by_t, runs = {}, {}
    for flips in product((0, 1), repeat=m):
        stream = tuple(i ^ flips[i // 2] for i in range(len(y)))
        assert train(y, stream) == (A, p)
        kept = tuple(i for i in stream if y[i])
        C, r = train(y, kept)
        by_t.setdefault(y[kept[-1]], []).append((C, r))
        runs[flips] = C, r
    roots = local_scores(y, ids, A, p, runs)
    sign_laws(y, ids, A, p, by_t)
    # Also check the full-vector bound without revealing T.
    bound = 2 ** (m - min(len(list(windows(y, a))) for a in (-1, 1)))
    for q in GRID:
        outcomes = [tuple(C + q*r[i] for i in ids) for group in by_t.values() for C, r in group]
        changes = Counter(tuple(sign(v-A-q*p[i]) for v, i in zip(row, ids)) for row in outcomes)
        if q >= 4:
            assert max(changes.values()) <= bound
        for tie in (-1, 1):
            classes = Counter(tuple(sign(v) or tie for v in row) for row in outcomes)
            if q > 2:
                assert max(classes.values()) <= bound
    for t, runs in by_t.items():
        starts = list(windows(y, -t))
        if not starts:
            continue
        selected = [i for j in starts for i in (j, j+1)]
        k = len(starts)
        # Each projected pair has multiplicities 1, 1, 2 out of four.
        assert len(runs) % (4**k) == 0
        expected = sorted(len(runs) * prod(w) // 4**k
                          for w in product((1, 1, 2), repeat=k))
        for q in GRID:
            scores = [tuple(C + q*r[i] for i in selected) for C, r in runs]
            assert sorted(Counter(scores).values()) == expected
            for tie in (-1, 1):
                classes = Counter(tuple(sign(v) or tie for v in row) for row in scores)
                if q < 2 or (q == 2 and tie == t):
                    assert len(classes) == 1
                else:
                    assert sorted(classes.values()) == expected
            changes = Counter(tuple(sign(v - A - q*p[i]) for v, i in zip(row, selected))
                              for row in scores)
            if q < 4 and A == 0:
                assert len(changes) == 1
            else:
                assert sorted(changes.values()) == expected
    return roots


def records():
    # One labelling per ordered list of unordered pair types, up to renaming IDs.
    for m in range(2, 6):
        for z in range(m):
            for partner in (-1, 1):
                for rest in product(((-1, -1), (-1, 1), (1, 1)), repeat=m - 1):
                    pairs = rest[:z] + ((0, partner),) + rest[z:]
                    y = sum(pairs, ())
                    if y.count(1) == m:
                        yield y
    # Overlapping opposite-type windows, with each possible last pair type.
    yield (0, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1)
    yield (0, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, 1, 1)
    yield (0, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1)
    # Two disjoint copies of a single type.
    yield (0, 1) + (-1, -1, -1, 1, 1, 1) * 2 + (1, -1)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    exhaustive()
    found = set()
    for count, labels in enumerate(records(), 1):
        found.update(conditional(labels))
    assert found == {("class", 2), ("class", 4), ("change", 4), ("change", 8)}
    print(f"Conditional laws and local scores checked on {count} records, including four larger cases")
    print("Positive class roots: 1/2, 1. Positive change roots: 1, 2.")
    print("Whole-vector sign identification and both window types checked at seven scales")
