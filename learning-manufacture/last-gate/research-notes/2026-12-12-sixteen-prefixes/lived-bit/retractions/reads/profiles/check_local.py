"""Finite checks for prediction.md and local.md. Python 3.10+, standard library.

The sampler and risk checks use exact integer masses or rational arithmetic.
The examples exercise the lemmas separately, at small sizes.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import prod

from check_profiles import bits, cylinder, run


def sampler():
    # Three blocks, four candidates, all visit patterns up to relabelling.
    f = 4
    cases = 0
    nonempty = Counter()
    for cap in (2, 3):
        base = 1 << cap
        patterns = [d for d in range(1, 8) if d.bit_count() <= cap]
        for ds in combinations_with_replacement(patterns, f):
            weight = [1 << d.bit_count() for d in ds]
            normalizer = 8 * base**f
            collision = sum(bool(a & b) for a in ds for b in ds)
            insuff, included = Counter(), Counter()
            total = 0
            for red, mark in product(range(8), range(1 << f)):
                flags = [w if mark >> i & 1 else base - w
                         for i, w in enumerate(weight)]
                left = [i for i in bits(mark) if not ds[i] & ~red]
                right = [i for i in bits(mark) if not ds[i] & red]
                # Sum directly over compatible ordered anchors. Each forced
                # colour removes a factor 1/2, each forced mark a denominator.
                forced = sum((1 << (ds[i] | ds[j]).bit_count()) * base**2
                             * prod(flags[h] for h in range(f) if h not in (i, j))
                             for i in left for j in right)
                assert forced == prod(flags) * base**2 * len(left) * len(right)
                total += forced
                for s in (1, 2):
                    if min(len(left), len(right)) < s:
                        insuff[s] += forced
                        continue
                    if forced:
                        nonempty[cap, s] += 1
                    for side, leg in enumerate((left, right)):
                        for i in leg:
                            included[s, side, i] += Fraction(s * forced, len(leg))
            assert total == normalizer * (f*f - collision)
            for s in (1, 2):
                assert insuff[s] <= 2 * s * base * f * normalizer
                for side, i in product(range(2), range(f)):
                    assert included[s, side, i] <= s * f * normalizer
            cases += 1
    assert len(nonempty) == 4
    print("Sampler families", cases, "positive outcomes", dict(sorted(nonempty.items())))


def visits_risk(paths):
    indices = range(4)
    changed = 0
    for x, (_, dx) in paths.items():
        for j, v in product(indices, range(3)):
            y = x[:j] + (v,) + x[j+1:]
            dy = paths[y][1]
            changed += sum(dx[i] != dy[i] for i in indices if i != j)
    influence = Fraction(changed, len(paths) * 4 * 3)
    print("Mean number of other visit sets changed", influence)
    for size in range(1, 5):
        losses, count = 0, 0
        for pool in combinations(indices, size):
            bins = defaultdict(Counter)
            for x, (q, ds) in paths.items():
                for i in pool:
                    bins[q, cylinder(x, pool), i, x[i]][ds[i]] += 1
                    count += 1
            losses += sum(row.total() - max(row.values()) for row in bins.values())
        risk = Fraction(losses, count)
        bound = Fraction(size - 1, 3) * influence
        assert risk <= bound
        print("Hidden positions", size, "optimal error", risk, "hybrid bound", bound)


def cells(paths):
    # Condition on P, the common exterior, Q, a second completion and
    # every possible nonempty pair of trimmed candidate lists. The list
    # probabilities need not be included for the pointwise checks.
    totals = Counter()
    for p in range(1, 16):
        pool = bits(p)
        fibres = defaultdict(list)
        for x, (q, _) in paths.items():
            fibres[q, cylinder(x, pool)].append(x)
        for fibre in fibres.values():
            bins = defaultdict(Counter)
            for x in fibre:
                for i in pool:
                    bins[i, x[i]][paths[x][1][i]] += 1
            pred = {key: max(row, key=row.get) for key, row in bins.items()}
            for y, red in product(fibre, range(16)):
                dy = paths[y][1]
                left = [i for i in pool if not dy[i] & ~red]
                right = [i for i in pool if not dy[i] & red]
                for s in range(1, min(len(left), len(right)) + 1):
                    for lr, lb in product(combinations(left, s), combinations(right, s)):
                        rectangles = defaultdict(list)
                        stems = [defaultdict(list), defaultdict(list)]
                        for x in fibre:
                            dx = paths[x][1]
                            a = tuple(i for i in lr if not dx[i] & ~red)
                            b = tuple(i for i in lb if not dx[i] & red)
                            key = (a, b, cylinder(x, a+b))
                            rectangles[key].append(x)
                            for side, (lst, own, hidden, colour) in enumerate(
                                    [(lr, a, b, red), (lb, b, a, 15 ^ red)]):
                                stem = cylinder(x, hidden)
                                guess = tuple(i for i in lst if dx[i] & colour
                                              and not pred[i, x[i]] & ~colour)
                                errors = {i for i in lst if pred[i, x[i]] != dx[i]}
                                assert set(guess) ^ set(own) <= errors
                                totals["mask errors"] += len(set(guess) ^ set(own))
                                for i in lst:
                                    if x[i] == y[i] and i not in errors:
                                        if pred[i, y[i]] == dy[i]:
                                            assert i in own
                                stems[side][stem].append((own, guess, key))
                            totals["points"] += 1
                        leg_sizes = {}
                        for key, group in rectangles.items():
                            legs = [{tuple(x[i] for i in foot) for x in group}
                                    for foot in key[:2]]
                            assert len(group) == len(legs[0]) * len(legs[1])
                            leg_sizes[key] = tuple(map(len, legs))
                            totals["two varying legs"] += int(min(leg_sizes[key]) > 1)
                            totals["rectangles"] += 1
                        for side, table in enumerate(stems):
                            for stem, row in table.items():
                                assert len({guess for _, guess, _ in row}) == 1
                                freq = Counter(own for own, _, _ in row)
                                # Density equals extension fraction times the
                                # conditional mask probability, exactly.
                                ambient = 3**(4 - len(stem))
                                for own, _, key in row:
                                    density = Fraction(leg_sizes[key][1-side], ambient)
                                    assert density == (Fraction(len(row), ambient)
                                                       * Fraction(freq[own], len(row)))
    assert totals["two varying legs"] and totals["mask errors"]
    print("Second completions", dict(sorted(totals.items())))


def certificates(paths):
    # In check_profiles.run each coordinate is read at most once per
    # block. The number of visiting blocks is its count on these runs.
    def count(x, i):
        return paths[x][1][i].bit_count()

    masks = sorted(range(16), key=int.bit_count)
    witness = {}
    for x, i in product(paths, range(4)):
        witness[x, i] = next(m for m in masks if i not in bits(m) and
                             all(count(x, i) == count(y, i) for y in paths
                                 if x[i] == y[i] and all(x[j] == y[j] for j in bits(m))))
    average = Fraction(sum(m.bit_count() for m in witness.values()), len(witness))
    failures, draws = Counter(), Counter()
    checks = 0
    for p in range(1, 16):
        pool = bits(p)
        fibres = defaultdict(list)
        for x in paths:
            fibres[cylinder(x, pool)].append(x)
        for group in fibres.values():
            lookup = defaultdict(set)
            for x in group:
                for i in pool:
                    lookup[i, x[i]].add(count(x, i))
            eligible = {i for i in pool if all(len(lookup[i, t]) == 1 for t in range(3))}
            for x in group:
                ds = paths[x][1]
                for i in pool:
                    union = 0
                    for t in range(3):
                        union |= witness[x[:i] + (t,) + x[i+1:], i]
                    if union & p == 0:
                        assert i in eligible
                    failures[len(pool)] += int(i not in eligible)
                    draws[len(pool)] += 1
                for red in range(16):
                    for i in eligible:
                        # Both colours occur as red while enumerating.
                        seen = (ds[i] & red).bit_count()
                        prediction = seen > 0 and lookup[i, x[i]] == {seen}
                        assert prediction == (not ds[i] & ~red)
                        checks += 1
    for m in draws:
        assert Fraction(failures[m], draws[m]) <= 3 * average * Fraction(m - 1, 3)
    print("Mean count certificate size", average, "private membership checks", checks)


def hidden_prefixes():
    # For every restriction on four rows and every control assignment,
    # check invertibility on the designated hidden controls and prefixes.
    rows = range(4)
    masks, tests = 0, 0
    for p in range(1, 1 << 12):
        chosen = [i for i in rows if (p >> (3*i)) & 7]
        assert len(chosen)//2 >= p.bit_count()//6
        pairs = [(i, j) for i, j in zip(chosen[::2], chosen[1::2])
                 if (p >> (3*i)) & 1 and (p >> (3*j)) & 6]
        if not pairs:
            continue
        masks += 1
        pivots = {i for i, _ in pairs}
        groups = defaultdict(set)
        for ctrl in product(range(3), repeat=4):
            fixed = tuple(ctrl[i] for i in rows if i not in pivots)
            outputs = tuple(sum(ctrl[:j+1]) % 3 for _, j in pairs)
            assert outputs not in groups[fixed]
            groups[fixed].add(outputs)
            tests += 1
        assert all(len(group) == 3**len(pairs) for group in groups.values())
    print("Prefix restrictions with qualifying pairs", masks, "control words tested", tests)


def compulsory():
    # Three initialization trits, three data trits, two selectors. The
    # incoming accumulator has already used data position zero. The two
    # adjacent layers may select the same position in the current block.
    def states(x):
        entry = (sum(x[:3]) + x[3]) % 3
        return entry, (entry + x[3+x[6]] + x[3+x[7]]) % 3

    cases = same = compensated = 0
    for x in product(range(3), repeat=8):
        entry, exit_state = states(x)
        for j in {3+x[6], 3+x[7]}:
            for salt in range(3):
                y = list(x)
                y[j] = (y[j] + 1) % 3
                if j == 3:
                    y[salt] = (y[salt] - 1) % 3
                    compensated += 1
                assert all(x[i] == y[i] for i in range(8) if i not in (salt, j))
                entry2, exit2 = states(y)
                assert entry2 == entry and exit2 != exit_state
                assert (exit2 - exit_state) % 3 == 1 + (x[6] == x[7])
                same += int(x[6] == x[7])
                cases += 1
    print("Compulsory probe witnesses", cases, "same target", same,
          "prefix compensated", compensated)


def small_graph():
    # Three parallel classes of lines in F_3^2. The toy graph does not
    # instantiate the large-parameter expansion estimate.
    tables = [tuple(3*x + (a*x + b) % 3 for x in range(3))
              for a, b in product(range(3), repeat=2)]
    neighbours = [{i for i, t in enumerate(tables) if j in t} for j in range(9)]
    assert all(len(n) == 3 for n in neighbours)
    for a in range(3):
        assert len(set().union(*tables[3*a:3*a+3])) == 9
    # Selectors sharing a block, including a layer boundary.
    blocks = [i//2 for i in range(9)]
    hist = Counter()
    for word in product(range(3), repeat=9):
        hits = [t[w] for t, w in zip(tables, word)]
        counts = tuple(len({blocks[i] for i in neighbours[j] if hits[i] == j})
                       for j in range(9))
        hist[counts] += 1
        for j in range(9):
            if all(hits[i] == j for i in neighbours[j]):
                assert counts[j] >= 2
    for c, freq in hist.items():
        used = set()
        for j, number in enumerate(c):
            if number < 2 and used.isdisjoint(neighbours[j]):
                used.update(neighbours[j])
        assert len(used) >= 3
        assert Fraction(freq, 3**9) <= Fraction(26, 27)**(len(used)//3)
    print("Small table graph", len(hist), "distinct block count vectors on",
          hist.total(), "selector words")


def forbidden_addresses():
    # Two selectors, one blue block, three shared data positions whose
    # scan is red. Every unused address is forbidden on the blue leg.
    cases = 0
    for data in product(range(3), repeat=3):
        fibres = Counter()
        for a, b in product(range(3), repeat=2):
            private = frozenset(range(3)) - {a, b}
            fibres[private, (data[a] + data[b]) % 3] += 1
        for (private, _), count in fibres.items():
            assert private
            assert Fraction(count, 9) <= Fraction(3-len(private), 3)**2
            assert Fraction(count, 9) <= Fraction(2, 3)**2
            cases += 1
    print("Blue leg density checks", cases)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    sampler()
    paths = {x: run(x) for x in product(range(3), repeat=4)}
    visits_risk(paths)
    cells(paths)
    certificates(paths)
    hidden_prefixes()
    compulsory()
    small_graph()
    forbidden_addresses()
