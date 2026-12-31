#!/usr/bin/env python3
"""Exact finite checks for signed adjacency traces in the pairing model.

Each matched pair of labelled stubs is one undirected edge with one random
weight. A loop has two possible departures and contributes twice its weight
on the diagonal. Parallel edges keep separate random variables. We group
pairings by the resulting labelled multigraph, retaining their multiplicities.

The two computations are independent. One sums integer matrix traces over
all weight assignments. The other walks oriented stubs and groups closed
walks by the multiplicities of the distinct pairs they used. No simulation,
floating point, or third-party packages are needed.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def pairings(stubs):
    """Match the first free stub to each possible partner, recursively."""
    if not stubs:
        yield ()
        return
    for i in range(1, len(stubs)):
        pair = stubs[0], stubs[i]
        for rest in pairings(stubs[1:i] + stubs[i+1:]):
            yield (pair,) + rest


def configurations(n, degree):
    total = n * degree
    check(total % 2 == 0, "unpaired stub")
    graphs = Counter()
    for matching in pairings(tuple(range(total))):
        edges = tuple(sorted((i // degree, j // degree) for i, j in matching))
        graphs[edges] += 1
    check(sum(graphs.values()) == prod(range(1, total, 2)), "pairing count")
    return graphs


def traces(n, edges, weights, limit):
    """Return tr(A^k) for k = 1,...,limit, using integer matrix products."""
    a = [[0] * n for _ in range(n)]
    for (u, v), weight in zip(edges, weights):
        a[u][v] += weight
        a[v][u] += weight
    power = a
    for k in range(1, limit + 1):
        yield sum(power[i][i] for i in range(n))
        if k != limit:
            power = [[sum(x*y for x, y in zip(row, col)) for col in a]
                     for row in power]  # A is symmetric.


def assignments(n, edges, limit):
    """Fair signs and centered Bernoulli(1/3) marks, both exact.

    A plus sign maps to 2/3 with mass 1/3, a minus to -1/3 with mass 2/3.
    Move the powers of three outside the integer matrix computation.
    """
    size = len(edges)
    fair, skew = [0] * limit, [0] * limit
    for signs in product((-1, 1), repeat=size):
        for j, t in enumerate(traces(n, edges, signs, limit)):
            fair[j] += t
        nums = [2 if s == 1 else -1 for s in signs]
        mass = 2 ** signs.count(-1)
        for j, t in enumerate(traces(n, edges, nums, limit)):
            skew[j] += mass * t
    return [(Fraction(f, 2**size), Fraction(b, 3**(size+k)))
            for k, (f, b) in enumerate(zip(fair, skew), 1)]


def check_cost(path, start, multiplicities):
    """Check length budgets on each surviving walk.

    Split the discovery tree into runs at traversals of non-tree edges.
    In a tree run, steps toward its destination are forced. Each choice to
    move away requires a later step back. The two orientations of a loop
    both count as non-tree traversals.
    """
    parent = {start: None}
    tree, chords = set(), set()
    runs, run_start, steps, crossings = [], start, 0, 0
    for u, v, edge in path:
        if v not in parent:
            parent[v] = u
            tree.add(edge)
        if edge in tree:
            steps += 1
        else:
            chords.add(edge)
            runs.append((run_start, u, steps))
            run_start, steps = v, 0
            crossings += 1
    runs.append((run_start, start, steps))
    e, v, g = len(multiplicities), len(parent), len(chords)
    check(g == e - v + 1 and len(tree) == v - 1, "discovery tree")
    check(len(path) >= 2*(v-1) + 2*g, "distinct pair budget")
    check(2*g <= crossings <= len(path) - 2*(v-1), "chord budget")

    def ancestors(x):
        nodes = set()
        while x is not None:
            nodes.add(x)
            x = parent[x]
        return nodes

    away = forced = 0
    for x, y, length in runs:
        distance = len(ancestors(x) ^ ancestors(y))
        check(distance <= length and (length-distance) % 2 == 0, "tree run")
        away += (length - distance) // 2
        forced += distance
    check(2*away + forced + crossings == len(path), "run accounting")
    check(len(path) >= 2*(away + g), "tree choice budget")


def closed_walks(n, edges, limit):
    departures = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        departures[u].append((u, v, i))
        departures[v].append((v, u, i))
    counts = [Counter() for _ in range(limit)]
    path, uses = [], [0] * len(edges)

    def visit(start, u):
        for step in departures[u]:
            _, v, edge = step
            uses[edge] += 1
            path.append(step)
            k = len(path)
            if v == start:
                shape = tuple(sorted(x for x in uses if x))
                counts[k-1][shape] += 1
                if k % 2 == 0 and shape[0] >= 2:
                    check_cost(path, start, shape)
            if k < limit:
                visit(start, v)
            path.pop()
            uses[edge] -= 1

    for start in range(n):
        visit(start, start)
    return counts


def audit(n, edges, limit):
    direct = assignments(n, edges, limit)
    counts = closed_walks(n, edges, limit)
    result = []
    for k, (hist, (fair, skew)) in enumerate(zip(counts, direct), 1):
        even = sum(c for shape, c in hist.items() if all(a % 2 == 0 for a in shape))
        survivors = {s: c for s, c in hist.items() if s[0] >= 2}
        bound = sum(survivors.values())
        # E[(B-1/3)^a] = (2^a + 2(-1)^a)/3^(a+1). The first moment is zero.
        weighted = sum(Fraction(c * prod(2**a + 2*(-1)**a for a in s),
                                3**(k+len(s))) for s, c in survivors.items())
        # |E X^a| <= E X^2 (2/3)^(a-2) for a >= 2.
        tighter = sum(c * Fraction(2, 9)**len(s) * Fraction(2, 3)**(k-2*len(s))
                      for s, c in survivors.items())
        check(fair == even, "fair sign trace")
        check(skew == weighted, "centered asymmetric trace")
        check(abs(skew) <= tighter <= bound and even <= bound, "walk bound")
        if k % 2 == 0:
            check(skew >= 0, "negative even trace")
            result.append((even, bound, skew))
    return result


def group(n, d, limit):
    graphs = configurations(n, d)
    pair_count = sum(graphs.values())
    sums = [[0, 0, 0] for _ in range(limit // 2)]
    checks = 0
    loops = parallels = 0
    for edges, mult in graphs.items():
        loops += mult * any(u == v for u, v in edges)
        parallels += mult * (len(set(edges)) < len(edges))
        for row, values in zip(sums, audit(n, edges, limit)):
            for j, value in enumerate(values):
                row[j] += mult * value
            checks += values[1]  # One cost check per walk, before reweighting.
    print(f"n={n}, d={d}: {pair_count} pairings, {len(graphs)} multigraphs, "
          f"{loops} pairings with loops, {parallels} with parallel edges")
    for k, row in enumerate(sums, 1):
        even, at_least_two, skew = (Fraction(x, pair_count) for x in row)
        print(f"  k={2*k}: {even}, {at_least_two}, {skew}")
    return pair_count, len(graphs), checks, any(b > a for a, b, _ in sums)


def cycle_control(length):
    """Independent vertex signs produce edge products with one cycle constraint."""
    n = length
    edges = [(i, (i+1) % n) for i in range(n)]
    plain = list(traces(n, edges, [1]*n, n))
    fair = [a for a, _ in assignments(n, edges, n)]
    words = Counter()
    for bits in product((-1, 1), repeat=n):
        word = tuple(bits[u]*bits[v] for u, v in edges)
        words[word] += 1
        check(prod(word) == 1, "cycle product")
        check(list(traces(n, edges, word, n)) == plain, "vertex sign conjugation")
    # Omitting any edge gives the full independent law. In particular every
    # incident pair of edge signs at a vertex looks independent and fair.
    for i in range(n):
        marginal = Counter()
        for word, mass in words.items():
            marginal[word[:i] + word[i+1:]] += mass
        check(len(marginal) == 2**(n-1) and set(marginal.values()) == {2},
              "proper edge marginal")
    check(plain[:-1] == fair[:-1], "premature cycle detection")
    check(plain[-1] - fair[-1] == 2*n, "first distinguishing trace")
    print(f"  C{n}: equal through k={n-1}, k={n} independent {fair[-1]}, "
          f"vertex products {plain[-1]}")


def star_control():
    """On the cubic K4 every incident triple is iid, yet closed walks differ."""
    edges = [(u, v) for u in range(4) for v in range(u+1, 4)]
    stars = [Counter() for _ in range(4)]
    plain = list(traces(4, edges, [1]*6, 4))
    fair = [a for a, _ in assignments(4, edges, 4)]
    for bits in product((-1, 1), repeat=4):
        word = tuple(bits[u]*bits[v] for u, v in edges)
        for i, star in enumerate(stars):
            star[tuple(w for e, w in zip(edges, word) if i in e)] += 1
        check(list(traces(4, edges, word, 4)) == plain, "K4 vertex products")
    check(all(len(s) == 8 and set(s.values()) == {2} for s in stars), "K4 star")
    check(plain[3] - fair[3] == 3*8, "three undirected four-cycles")
    print(f"  K4: all 4 incident triples iid, k=4 independent {fair[3]}, "
          f"vertex products {plain[3]}")


def main():
    print("Pairing averages of unnormalized traces")
    print("Each row gives the fair trace, the count with no singleton pair, "
          "and the centered Bernoulli(1/3) trace.")
    totals = [0, 0, 0]
    strict = False
    for n, d in ((1, 4), (2, 2), (2, 3), (3, 2), (4, 2), (3, 4), (4, 3)):
        a, b, c, gap = group(n, d, 6)
        strict |= gap
        for i, value in enumerate((a, b, c)):
            totals[i] += value
    check(strict, "missing odd multiplicities above one")
    print(f"Totals: {totals[0]} pairings, {totals[1]} multigraphs, "
          f"{totals[2]} walk cost checks before pairing multiplicities.")
    print("Negative controls with fair vertex products")
    star_control()
    for length in (3, 4, 6):
        cycle_control(length)
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
