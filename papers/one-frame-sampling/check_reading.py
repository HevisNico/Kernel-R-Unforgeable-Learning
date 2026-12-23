"""Finite checks for When reading changes the reader. No third-party libraries.

Run with Python 3.10+ and assertions enabled. These are small exact tests of
the statements and one floating-point check of the geometric construction.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import asin, cos, dist, floor, pi, sin, sqrt

HALF = F(1, 2)
BITS = (0, 1)


def words(t):
    return product(BITS, repeat=t)


def check_observations():
    n_hist = n_suffix = 0
    for i in range(-4, 5):
        a = F(i, 8)
        row = [[HALF + a * (z + b - 1) for b in BITS] for z in BITS]
        assert all(0 <= p <= 1 for r in row for p in r)
        for start in BITS:
            for history in words(8):
                prob = F(1)
                z = start
                for new in history:
                    p = row[z][1 - z]
                    prob *= p if new else 1 - p
                    z = new
                assert prob == F(1, 256)
                n_hist += 1
        # The two laws after a ready trial. State 1 means unavailable.
        live, replay = row[0][1], row[0][0]
        assert (1 - replay) - (1 - live) == a
        for p in (live, replay):
            assert (1 - p) * row[0][1] + p * row[1][0] == HALF
        for j in range(8):
            for v in words(j):
                pair = [live, replay]
                for b in v:
                    pair = [(1 - p) * row[0][b] + p * row[1][b] for p in pair]
                assert pair[0] - pair[1] == a ** (j + 1)
                n_suffix += 1
    print(f"Prop. 1 / eq. (2)   {n_hist} natural paths, {n_suffix} imposed suffixes")


def tree(f):
    """Return both the range and the worst sum over all stopping prefixes."""
    if len(f) == 1:
        return 0, 0
    n = len(f) // 2
    left, right = f[:n], f[n:]
    diff = tuple(y - x for x, y in zip(left, right))
    g = max(0, min(diff), -max(diff))
    osc = max(f) - min(f)
    child = [tree(left), tree(right)]
    assert all(r + g <= osc for r, _ in child)
    worst = max(osc, g + max(s for _, s in child))
    assert worst <= osc
    return osc, worst


def check_bounds():
    count = 0
    for depth, levels in [(3, 3), (4, 2)]:
        # Integer values are probabilities scaled by levels - 1.
        for f in product(range(levels), repeat=2**depth):
            assert tree(f)[1] <= levels - 1
            count += 1
    print(f"Theorem 2            {count} complete response tables")

    # Saturation forces p(0...0)=0 and p(1...1)=1. Enumerate candidate
    # updates on a grid and test the age-zero gap at both extreme pasts.
    accepted = checked = 0
    for a, b, c, d in product((F(i, 4) for i in range(5)), repeat=4):
        # Rows give P(new state = 1 | current state, imposed operation).
        row = ((a, c), (b, d))
        checked += 1
        # The time-dependent argument on p. 8 is a per-step inequality.
        eta = min(c - a, d - b)
        if eta > 0:
            assert max(abs(b - a), abs(d - c)) <= 1 - eta
        if a != 0 or d != 1 or c - a != d - b or c == 0:
            continue
        accepted += 1
        lam = b
        assert 0 <= lam < 1 and c == 1 - lam
        table = {}
        for w in words(8):
            p = F(0)
            for bit in w:
                p = (1 - p) * row[0][bit] + p * row[1][bit]
            table[w] = p
            assert p == sum((1 - lam) * lam**j * x for j, x in enumerate(reversed(w)))
        for w, p in table.items():
            for i, bit in enumerate(w):
                if bit == 0:
                    other = w[:i] + (1,) + w[i + 1:]
                    assert table[other] - p == (1 - lam) * lam**(7 - i)
        assert sum((1 - lam) * lam**j for j in range(8)) + lam**8 == 1
    assert accepted == 4
    print(f"Cor. 3 / Theorem 4   {checked} grid rules, {accepted} candidates, all 8-step flips")


def closure(start, next_states):
    reached = {start}
    pending = [start]
    while pending:
        for v in next_states(pending.pop()):
            if v not in reached:
                reached.add(v)
                pending.append(v)
    return frozenset(reached)


def direct_gap(pairs, n):
    # For every reachable pair (x,y) we want f(x)-f(y) >= gap.
    # A directed cycle gives zero. Otherwise the optimum is the reciprocal
    # of the longest path length, attained by scaled longest-path labels.
    lengths = [0] * n
    for _ in range(n):
        old = lengths.copy()
        for x, y in pairs:
            lengths[x] = max(lengths[x], 1 + old[y])
        if lengths == old:
            return F(1, max(lengths))
    return F(0)


def projected_gap(pairs, actions, classes):
    if len(classes) == 1:
        return F(0)
    if len(classes) == 3:
        # Three singleton closed classes on three states force identity.
        assert len(pairs) == 1
        x, y = next(iter(pairs))
        return F(x != y)
    # Two classes have at most one transient. Ignore self-loops in its
    # reference walk and record its chance to enter the first class.
    left, right = classes
    h = {}
    for x in range(3):
        if x in left or x in right:
            h[x] = F(x in left)
        else:
            exits = [a[x] for a in actions if a[x] != x]
            h[x] = F(sum(y in left for y in exits), len(exits))
    diffs = [h[x] - h[y] for x, y in pairs]
    return max(F(0), min(diffs), -max(diffs))


def check_finite_tests():
    states = range(3)
    count = Counter()
    for actions in product(product(states, repeat=3), repeat=2):
        reach = {closure(x, lambda z: (a[z] for a in actions)) for x in states}
        classes = sorted((s for s in reach if not any(t < s for t in reach)), key=min)
        for initial in product(states, repeat=2):
            orbit = closure(initial, lambda xy: ((a[xy[0]], a[xy[1]]) for a in actions))
            gap = direct_gap(orbit, len(states))
            assert gap == projected_gap(orbit, actions, classes)
            count[gap] += 1
    assert sum(count.values()) == 3**6 * 9
    print(f"Theorem 5            {sum(count.values())} map-pair / initial-pair cases")
    print("                     " + ", ".join(f"D={g}: {count[g]}" for g in sorted(count)))


def check_shells():
    # m=3, floating point. Every continuation either stays transient, reaches
    # the centre, or hits a later point. Check all these scores separately.
    m = 3
    tol = 1e-12
    basis = [(1/sqrt(2), -1/sqrt(2), 0), (1/sqrt(6), 1/sqrt(6), -2/sqrt(6))]
    center = (1/m,) * m
    for eps in (0.005, 0.002, 0.001):
        n = floor(pi / asin(2 * sqrt(m * eps)))
        directions = []
        for i in range(n):
            angle = 2 * pi * i / n
            e = tuple(cos(angle) * x + sin(angle) * y for x, y in zip(*basis))
            assert all(dist(e, d) + tol >= 4 * sqrt(m * eps) for d in directions)
            directions.append(e)
        points = []
        tests = []
        for t in range(floor(1 / (8 * m * eps)) + 1):
            radius = 1 / (2 * m) - t * 2 * eps
            for e in directions:
                p = tuple(1/m + radius * x for x in e)
                assert min(p) >= 0 and abs(sum(p) - 1) < tol
                points.append(p)
                tests.append(tuple((1 - x)/2 for x in e))
        for i, f in enumerate(tests):
            def score(p):
                return sum(x * y for x, y in zip(f, p))
            old = score(points[i])
            assert 0.5 - old >= eps - tol
            assert score(center) - old >= eps - tol
            assert all(score(p) - old >= eps - tol for p in points[i + 1:])
        print(f"Theorem 6 example    m=3, epsilon={eps}, {len(points)} guaranteed steps")


def check_source():
    trials = 0
    for n in range(1, 6):
        for k in range(1, n + 1):
            best = F(1)
            for record in product(range(k), repeat=n):
                # Count the two observation laws on a common N^2 grid.
                live = Counter((record[u], u) for u, _ in product(range(n), repeat=2))
                play = Counter((record[u], v) for u, v in product(range(n), repeat=2))
                err = F(sum((live & play).values()), 2 * n**2)
                best = min(best, err)
                trials += 1
            q, r = divmod(n, k)
            assert best == F((k-r)*q**2 + r*(q+1)**2, 2*n**2)
    print(f"Prop. 7              {trials} record maps for 1 <= K <= N <= 5")




def check_stochastic():
    # Two distinct starting states x,y feed the same two absorbing states
    # in one step. The four entries are the probabilities of the first
    # absorbing state for x,y under each operation.
    checked = 0
    nontrivial = 0
    for a, b, c, d in product((F(i, 4) for i in range(5)), repeat=4):
        # The optimal direct test can give score 1 to x and 0 to y.
        # At later times any terminal contrast in [-1,1] is admissible.
        # Its two linear margins intersect at zero unless identical.
        direct = max(min(1, (a-b)*t, (c-d)*t) for t in (-1, 0, 1))
        # H projects even the first two states by the reference walk.
        hx, hy = (a+c)/2, (b+d)/2
        proj = max(min((hx-hy)*t, (a-b)*t, (c-d)*t) for t in (-1, 0, 1))
        assert direct == proj
        nontrivial += int(0 < direct < 1)
        checked += 1
    print(f"Theorem 5            {checked} absorbing examples, {nontrivial} with 0 < D < 1")


def check_code_changes():
    # A case is (permutation group, unnormalised invariant weights).
    ident = (0, 1, 2, 3)
    common = [ident, (3, 2, 1, 0)]
    separate = [tuple(x ^ mask for x in ident) for mask in ident]
    cases = [
        (common, (1, 1, 1, 1)),
        (common, (1, 3, 3, 1)),
        (separate, (1, 1, 1, 1)),
        ([ident, (1, 0, 2, 3)], (2, 2, 1, 3)),
        ([ident, (1, 2, 0, 3), (2, 0, 1, 3)], (1, 1, 1, 5)),
    ]
    ntested = 0
    for case, (group, w) in enumerate(cases):
        assert all(w[g[x]] == w[x] for x in ident for g in group)
        assert all(tuple(g[h[x]] for x in ident) in group for g in group for h in group)
        mass = sum(w)
        reps = [min(g[x] for g in group) for x in ident]
        orbits = sorted(set(reps))
        for k in range(1, 5):
            best_avg, best_worst = F(1), F(1)
            optimal = set()
            for code in product(range(k), repeat=4):
                # Optimise a decision against the uniform mixture of changes
                # directly on records and raw returned symbols.
                playback = Counter()
                live = [Counter() for g in group]
                for x in ident:
                    for y in ident:
                        playback[code[x], y] += w[x]*w[y]
                    for i, g in enumerate(group):
                        live[i][code[x], g[x]] += w[x]*mass
                choose_live = {
                    obs for obs, weight in playback.items()
                    if sum(t[obs] for t in live) >= len(group)*weight
                }
                fp = sum(playback[obs] for obs in choose_live)
                errors = [F(fp + sum(t[obs] for obs in t if obs not in choose_live),
                            2*mass**2) for t in live]
                avg = sum(errors)/len(group)
                if avg < best_avg:
                    optimal.clear()
                    best_avg = avg
                if avg == best_avg:
                    optimal.add(code)
                best_worst = min(best_worst, max(errors))
                ntested += 1
            # Compute the theorem's formula using only orbit partitions.
            pred = F(1)
            for groups in product(range(k), repeat=len(orbits)):
                cells = Counter()
                for x in ident:
                    cells[groups[orbits.index(reps[x])]] += w[x]
                pred = min(pred, F(sum(m*m for m in cells.values()), 2*mass**2))
            assert pred == best_avg == best_worst
            if (case, k) == (0, 2):
                assert pred == F(1, 4)
                assert optimal == {(0, 1, 1, 0), (1, 0, 0, 1)}
            if case == 2:
                assert pred == HALF
    live = [u + tuple(b ^ f for b in u) for u in words(2) for f in BITS]
    for i in range(4):
        three = Counter(t[:i] + t[i+1:] for t in live)
        assert three == Counter(words(3))
    print(f"Theorem 8            {ntested} encoders, 5 symmetry / weight cases")
    print("                     Common reversal: exactly two optimal one-bit encoders")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this file without -O so assertions are enabled.")
    check_observations()
    check_bounds()
    check_finite_tests()
    check_stochastic()
    check_shells()
    check_source()
    check_code_changes()
    print("All checks passed.")
