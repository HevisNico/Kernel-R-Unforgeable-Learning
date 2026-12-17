"""Small independent checks for memory.tex. Python 3.10+, standard library."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import isclose, log, log2

if not __debug__:
    raise RuntimeError("Run without -O so the checks are enabled.")


def extend(space, word):
    return space | {x ^ word for x in space}


def rank(words):
    basis = {}
    for value in words:
        while value:
            i = value.bit_length()
            if i not in basis:
                basis[i] = value
                break
            value ^= basis[i]
    return len(basis)


def affine(points):
    offset = next(iter(points))
    return len(points) == 1 << rank(x ^ offset for x in points)


def components(points, weights, r):
    # Direct graph search, independent of the span description.
    unseen = set(points)
    result = []
    while unseen:
        stack = [unseen.pop()]
        part = set(stack)
        while stack:
            x = stack.pop()
            found = {y for y in unseen if weights[x ^ y] <= r}
            unseen -= found
            stack.extend(found)
            part.update(found)
        result.append(frozenset(part))
    return result


def subspaces(weights):
    # Dynamic programming over every possible one-word extension.
    # Entry j minimizes the sum of weights of j independent vectors.
    layer = {frozenset({0}): (0,)}
    while layer:
        following = {}
        for space, best in layer.items():
            yield space, best
            for x, w in enumerate(weights):
                if x in space:
                    continue
                larger = extend(space, x)
                cand = best + (best[-1] + w,)
                if larger in following:
                    cand = tuple(map(min, cand, following[larger]))
                following[larger] = cand
        layer = following


def check_bases(prices):
    weights = [sum(p for i, p in enumerate(prices) if x >> i & 1)
               for x in range(1 << len(prices))]
    spaces = budgets = 0
    for space, best in subspaces(weights):
        k = len(best) - 1
        assert len(space) == 1 << k
        curve = []
        for r in range(sum(prices)):
            parts = components(space, weights, r)
            nr = len(parts)
            h = nr.bit_length() - 1
            assert nr == 1 << h and all(len(p) * nr == len(space) for p in parts)
            curve.append(h)
        for s in range(k + 1):
            assert best[k - s] == sum(max(h - s, 0) for h in curve)
            budgets += 1
        spaces += 1
    return spaces, budgets


def graph_example():
    edges = list(combinations(range(4), 2))
    inc = [sum(1 << i for i, edge in enumerate(edges) if v in edge)
           for v in range(4)]
    cycles = [x for x in range(64) if all((x & m).bit_count() % 2 == 0 for m in inc)]
    pairs = [3*a + 12*b + 48*c for a, b, c in product(range(2), repeat=3)]
    weights = list(map(int.bit_count, range(64)))
    for space, step in ((pairs, 2), (cycles, 3)):
        curve = [log2(len(components(space, weights, r))) for r in range(6)]
        assert curve == [3] * step + [0] * (6 - step)
    print("Three pairs and K4 even subgraphs     6 and 9 reads")


def tree_statistics(m):
    n = 1 << m
    bits = tuple(range(m))
    forms = [tuple(((x & a).bit_count() + b) % 2 for x in range(n))
             for a in range(n) for b in (0, 1)]
    costs = {}
    tight = 0
    for f in product(range(2), repeat=n):
        @cache
        def total(points, free):
            if len({f[i] for i in points}) == 1:
                return 0
            return len(points) + min(
                sum(total(tuple(x for x in points if x >> i & 1 == b),
                          tuple(j for j in free if j != i)) for b in (0, 1))
                for i in free)

        cost = total(tuple(range(n)), bits)
        inf = sum(f[x] != f[x ^ (1 << i)] for i in bits for x in range(n))
        err = min(sum(a != b for a, b in zip(f, form)) for form in forms)
        assert cost >= inf + 2 * err
        assert (cost == inf) == (err == 0)
        tight += cost == inf + 2 * err
        costs[f] = Q(cost, n)
    print(f"Boolean functions on {m} bits           {len(costs)} ({tight} tight in (7))")
    return costs


def entropy(counts):
    total = sum(counts)
    return sum(c / total * log2(total / c) for c in counts if c)


def check_maps():
    costs = tree_statistics(2)
    weights = [0, 1, 1, 2]
    targets = set()
    for size in (1, 2, 4):
        for subset in combinations(range(4), size):
            targets.update(permutations(subset * (4 // size)))
    optimum = {}
    for a, b in product(costs, repeat=2):
        law = tuple(sorted(x + 2*y for x, y in zip(a, b)))
        cost = costs[a] + costs[b]
        optimum[law] = min(optimum.get(law, cost), cost)
    for law, best in optimum.items():
        counts = Counter(law)
        area = sum(entropy([sum(counts[x] for x in p)
                            for p in components(counts, weights, r)]) for r in range(2))
        # Integer transportation with denominator four amounts to a matching.
        dist = min(sum(weights[x ^ y] for x, y in zip(law, target))
                   for target in targets) / 4
        assert best + 1e-12 >= area + 2 * dist
        assert isclose(area, best, abs_tol=1e-12) == (dist == 0)
    print(f"Two-bit maps and distinct laws       {len(costs)**2} and {len(optimum)}")
    check_overlap(costs)


def check_overlap(costs):
    # All maps on two tape bits with three binary outputs, all affine targets.
    weights = list(map(int.bit_count, range(8)))
    targets = {}
    for space, _ in subspaces(weights):
        for x in range(8):
            target = frozenset(y ^ x for y in space)
            targets[target] = [log2(len(components(target, weights, r)))
                               for r in range(3)]
    assert len(targets) == 51
    comparisons = successes = 0
    for a, b, c in product(costs, repeat=3):
        law = Counter(x + 2*y + 4*z for x, y, z in zip(a, b, c))
        cost = float(costs[a] + costs[b] + costs[c])
        for target, curve in targets.items():
            shared = {v: min(law[v]/4, 1/len(target)) for v in target if law[v]}
            beta = sum(shared.values())
            comparisons += 1
            if not beta:
                continue
            successes += 1
            area = sum(entropy([sum(shared[v] for v in p)
                                for p in components(shared, weights, r)])
                       for r in range(3))
            bound = sum(max(0, h + log2(beta)) for h in curve)
            assert cost + 1e-12 >= beta * log(2) * area
            assert area + 1e-12 >= bound
    print(f"Map-target pairs and overlaps > 0    {comparisons} and {successes}")


def check_stopping():
    # Three independent bits have multiplicities 1, 2 and 2.
    # Allow every binary split of eight states. Count paths that cross at some time.
    code = [x + 6*y + 24*z for x, y, z in product(range(2), repeat=3)]
    weights = list(map(int.bit_count, range(32)))
    all_points = frozenset(code)
    areas = {}
    for mask in range(1, 256):
        points = frozenset(v for i, v in enumerate(code) if mask >> i & 1)
        areas[points] = sum(entropy([len(c) for c in components(points, weights, r)])
                            for r in range(5))
    after = [5, 3, 1]  # weights 1, 2, 2
    for t in (1, 2):
        @cache
        def payoff(points, depth):
            if not points or depth + t >= 3:
                return 0
            if areas[points] <= after[depth + t] + 1e-12:
                return len(points)
            return max(payoff(frozenset(left), depth + 1)
                       + payoff(points.difference(left), depth + 1)
                       for k in range(len(points)//2 + 1)
                       for left in combinations(sorted(points), k))

        # Using the area in place of exact cost only enlarges the event.
        assert payoff(all_points, 0) <= 8 / (1 << t)
    print("Adaptive stopping on eight states    both nontrivial integer slacks")


def partitions(n):
    """Restricted growth strings, one per unlabeled partition."""
    if n == 1:
        yield (0,)
        return
    for seq in partitions(n - 1):
        for x in range(max(seq) + 2):
            yield seq + (x,)


def return_kernel(m, boundary):
    # Solve the linear systems for hitting each boundary vertex.
    outside = sorted(set(range(1 << m)) - set(boundary))
    order = outside + boundary
    h = len(outside)
    rows = []
    for x in outside:
        row = [Q(int(x == y) * m) for y in order]
        for i in range(m):
            j = order.index(x ^ (1 << i))
            row[j] += -1 if j < h else 1
        rows.append(row)
    for j in range(h):
        assert rows[j][j]
        rows[j] = [v / rows[j][j] for v in rows[j]]
        for k in range(h):
            if k != j:
                rows[k] = [a - rows[k][j] * b for a, b in zip(rows[k], rows[j])]
    hit = {x: rows[i][h:] for i, x in enumerate(outside)}
    for x in boundary:
        hit[x] = [Q(int(x == y)) for y in boundary]
    matrix = [[sum(hit[x ^ (1 << i)][j] for i in range(m)) / m
               for j in range(len(boundary))] for x in boundary]
    assert all(min(row) >= 0 and sum(row) == 1 for row in matrix)
    assert matrix == list(map(list, zip(*matrix)))
    return matrix


def check_returns():
    tests = 0
    for mask in range(1, 256):
        points = [x for x in range(8) if mask >> x & 1]
        kernel = return_kernel(3, points)
        n = len(points)
        for labels in partitions(n):
            change = sum((kernel[i][j] for i in range(n) for j in range(n)
                          if labels[i] != labels[j]), Q(0)) / n
            lhs = log(2) * entropy(list(Counter(labels).values()))
            assert lhs <= 3 * change + 1e-12
            tests += 1
        # Independently compare return costs to one-step costs on all cuts.
        for f in range(256):
            transitions = sum((f >> x ^ f >> (x ^ (1 << i))) & 1
                              for x in range(8) for i in range(3))
            diffs = sum(kernel[i][j] for i, x in enumerate(points)
                        for j, y in enumerate(points) if (f >> x ^ f >> y) & 1)
            assert 3 * diffs <= transitions
    print(f"Return sets and label partitions     255 and {tests}")
    print(f"Excursion comparisons on cuts        {255*256}")


def replay():
    def run(x):
        left, right, a, b, c = (x >> i & 1 for i in range(5))
        t = left * right
        return x | (t << 5) | (a*b << 6) | (c*t << 7)

    def evaluate(x, mask):
        return (run(x) & mask).bit_count() & 1

    def columns(points):
        return [sum(evaluate(x, 1 << i) << j for j, x in enumerate(points))
                for i in range(8)]

    points = list(range(32))
    terminal = 4 + 8 + 16 + 32
    recorded = [x for x in points if not evaluate(x, terminal)]
    assert len(recorded) == 16
    for table, expected in ((points, (5, 6, 7, 8)), (recorded, (5, 5, 6, 7))):
        cols = columns(table)
        assert tuple(rank(cols[:i] + [(1 << len(table)) - 1])
                     - 1 for i in range(5, 9)) == expected
    assert cols[2] ^ cols[3] == cols[4] ^ cols[5]

    # Every affine piece containing the input (1,1,0,0,0).
    large = 0
    for space, _ in subspaces([1]*32):
        if len(space) >= 8:
            assert not affine({run(x ^ 3) for x in space})
            large += 1

    def valid(masks):
        blocks = {}
        for x in points:
            key = tuple(evaluate(x, m) for m in masks)
            blocks.setdefault(key, set()).add(run(x))
        return all(map(affine, blocks.values()))

    tested = 0
    for pair in combinations(range(1, 256), 2):
        assert not valid(pair)
        tested += 1
    assert valid((terminal, 4 + 8, 1))
    print(f"Large affine pieces through one row  {large} excluded")
    print(f"Pairs of nonzero parity masks        {tested} excluded, one triple verified")


def check_messages():
    # For three disjoint groups of size 1, 2 and 3, enumerate all partitions.
    code = [x + 6*y + 56*z for x, y, z in product(range(2), repeat=3)]
    weights = list(map(int.bit_count, range(64)))
    counts = [0, 0]
    tested = 0
    for part in partitions(8):
        tested += 1
        blocks = [{x for x, y in zip(code, part) if y == label}
                  for label in range(max(part) + 1)]
        for s in (1, 2):
            if len(blocks) > 1 << s:
                continue
            mean = sum(len(p) * entropy([len(b) for b in components(p, weights, r)])
                       for p in blocks for r in range(6)) / 8
            optimum = 3 if s == 1 else 1
            qmask = 56 if s == 1 else 62
            residual = sum(len(p) * entropy(list(Counter(x & qmask for x in p).values()))
                           for p in blocks) / 8
            assert mean + 1e-12 >= optimum + residual
            if isclose(mean, optimum):
                counts[s-1] += 1
                assert all(affine(p) and len({x & qmask for x in p}) == 1 for p in blocks)
    assert counts == [1, 1]
    print(f"Partitions of the eight states       {tested}, unique optimum at 1 and 2 bits")


def check_mixtures():
    a = {0, 7, 56, 63}
    b0 = {0, 15, 51, 60}
    offset = min(set(range(64)) - {x ^ y for x in a for y in b0})
    b = {offset ^ y for y in b0}
    assert not a & b
    weights = list(map(int.bit_count, range(64)))
    laws = []
    for core, expected in ((a, 6), (b, 8)):
        assert sum(log2(len(components(core, weights, r))) for r in range(6)) == expected
        counts = [1 + 112*(x in core) for x in range(64)]
        assert sum(counts) == 512
        assert all(sum(counts[x] for x in range(64) if x >> i & 1) == 256
                   for i in range(6))
        assert len(components(range(64), weights, 1)) == 1
        laws.append(counts)
    assert sorted(laws[0]) == sorted(laws[1])
    assert sum(abs(x-y) for x, y in zip(*laws)) == 896
    print("Full-support mixtures                TV 7/8, core areas 6 and 8")


def main():
    unweighted = [check_bases([1]*n) for n in range(1, 7)]
    assert [a for a, _ in unweighted] == [2, 5, 16, 67, 374, 2825]
    print("Binary spaces in dimensions 1 to 6   " + str(sum(a for a, _ in unweighted)))
    print("Integer disclosure budgets           " + str(sum(b for _, b in unweighted)))
    totals = check_bases([1, 2, 3, 5, 8])
    print("Priced spaces and budgets            %d and %d" % totals)
    graph_example()
    tree_statistics(3)
    check_maps()
    check_returns()
    check_messages()
    check_stopping()
    replay()
    check_mixtures()
    print("All checks passed.")


if __name__ == "__main__":
    main()
