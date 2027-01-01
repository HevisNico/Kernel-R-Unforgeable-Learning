#!/usr/bin/env python3
"""Check the two-branch charge condition by enumerating a ten-vertex example.

Run with python3 -B charges.py (Python 3.10+, standard library).
The two branches use p = 2 and p = 3. B is bipartite and cubic.
The charge test allows any matching F with B-F connected. We check all endpoint
values for one such F and give a disconnected counterexample on the same B.
These tests operate on edge symbols and make no claim about tensor rank.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb

LEFT = range(5)
RIGHT = range(5, 10)
N = len(LEFT) + len(RIGHT)
B = tuple((i, 5 + (i + j) % 5) for i in LEFT for j in (0, 1, 3))
F = ((0, 5), (1, 6), (3, 8), (4, 7))
CORE = tuple(e for e in B if e not in F)
ROOT = 2
T = len(F)
ZERO = (0,) * T


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def matching(edges):
    return set(edges) <= set(B) and len({v for e in edges for v in e}) == 2 * len(edges)


def components(edges):
    neighbors = [set() for _ in range(N)]
    for x, y in edges:
        neighbors[x].add(y)
        neighbors[y].add(x)
    unseen = set(range(N))
    while unseen:
        stack = [unseen.pop()]
        part = set(stack)
        while stack:
            new = neighbors[stack.pop()] & unseen
            stack.extend(new)
            part.update(new)
            unseen -= new
        yield part


def expansion(edges):
    return min(
        Fraction(sum((x in side) != (y in side) for x, y in edges), size)
        for size in range(1, N // 2 + 1)
        for side in combinations(range(N), size)
    )


def check_graph():
    check(len(set(B)) == len(B) and all(x in LEFT and y in RIGHT for x, y in B),
          "B must be simple and bipartite")
    check(all(sum(v in e for e in B) == 3 for v in range(N)), "B must be cubic")
    check(ROOT in LEFT and matching(F) and len(list(components(CORE))) == 1,
          "expected a left root and a matching with B-F connected")
    print(f"B has {N} vertices, {len(B)} edges and unit charge at vertex {ROOT}.")
    print(f"F = {F}. B-F is connected with {len(CORE)} edges.")
    print(f"Edge expansion in this example is {expansion(B)} for B and {expansion(CORE)} for B-F.")

    # Find the first size at which deleting more edges can destroy the giant component.
    failures = Counter()
    for k in range(len(CORE) + 1):
        for removed in combinations(CORE, k):
            if 2 * max(map(len, components(set(CORE) - set(removed)))) <= N:
                failures[k] += 1
    k = min(failures)
    print(f"Checked {2 ** len(CORE)} further deletion sets. Exactly {failures[k]} "
          f"minimum sets of size {k} leave no component larger than {N // 2}.")


def attainable(p, edges):
    """Count all unsigned sum vectors directly, before using any charge criterion."""
    counts = Counter()
    for labels in product(range(p), repeat=len(edges)):
        sums = [0] * N
        for z, (u, v) in zip(labels, edges):
            sums[u] += z
            sums[v] += z
        counts[tuple(s % p for s in sums)] += 1
    check(sum(counts.values()) == p ** len(edges), "missing edge assignments")
    return counts


def residual(p, boundary, left, right):
    rhs = [int(i == ROOT) for i in range(N)]
    for (u, v), a, b in zip(boundary, left, right, strict=True):
        rhs[u] = (rhs[u] - a) % p
        rhs[v] = (rhs[v] - b) % p
    return tuple(rhs)


def check_branch(p):
    counts = attainable(p, CORE)
    multiplicity = p ** (len(CORE) - N + 1)
    check(len(counts) == p ** (N - 1) and set(counts.values()) == {multiplicity},
          "unexpected sum-vector counts")
    accepted = set()
    for values in product(range(p), repeat=2 * T):
        left, right = values[:T], values[T:]
        feasible = residual(p, F, left, right) in counts
        check(feasible == ((1 - sum(left) + sum(right)) % p == 0), (p, values))
        if feasible:
            accepted.add((left, right))
    print(f"p = {p}. Checked {p ** len(CORE)} assignments, {len(counts)} distinct "
          f"sum vectors, multiplicity {multiplicity}.")
    print(f"  Accepted {len(accepted)} of {p ** (2 * T)} endpoint patterns.")

    # Matching alone is insufficient. Here vertices 0 and ROOT lie in different
    # components, each with a nonzero signed charge, although the total vanishes.
    cut = ((0, 5), (1, 6), (2, 8), (3, 9))
    rest = tuple(e for e in B if e not in cut)
    rhs = residual(p, cut, (1, 0, 0, 0), (0,) * len(cut))
    totals = [sum(rhs[i] if i in LEFT else -rhs[i] for i in part) % p
              for part in components(rest)]
    check(matching(cut) and len(totals) == 2 and all(totals) and sum(totals) % p == 0,
          "disconnected example")
    check(rhs not in attainable(p, rest), "unexpected disconnected filling")
    print("  The disconnected example fails despite zero total signed charge.")
    return accepted


def check_slice(mod2, mod3, alphabet):
    outcomes = {}
    for x in product(range(2), repeat=T):
        for y in product(range(alphabet), repeat=T):
            ok = (x, ZERO) in mod2 or (y, ZERO) in mod3
            check(ok == (sum(x) % 2 == 1 or sum(y) % 3 == 1), (x, y))
            check(((y, ZERO) in mod3) == ((ZERO, tuple(-a % 3 for a in y)) in mod3),
                  "wrong sign on the right")
            outcomes[x, y] = ok
    repairs = Counter()
    for (x, y), ok in outcomes.items():
        if ok:
            continue
        for i in range(T):
            check(outcomes[x[:i] + (1 - x[i],) + x[i+1:], y], "failed x flip")
        count = sum(outcomes[x, y[:i] + (b,) + y[i+1:]]
                    for i in range(T) for b in range(alphabet) if b != y[i])
        repairs[T + count] += 1
    expected = Counter()
    if T == 0:
        expected[0] = 1
    elif alphabet == 2:
        # A binary y of weight 0 mod 3 needs a zero changed to one.
        # At weight 2 mod 3, it needs a one changed to zero.
        for weight in range(T + 1):
            if weight % 3 != 1:
                count = T - weight if weight % 3 == 0 else weight
                expected[T + count] += 2 ** (T - 1) * comb(T, weight)
    else:
        expected[2 * T] = 2 ** T * 3 ** (T - 1)
    check(repairs == expected, "single-coordinate changes")
    print(f"Binary x, y alphabet size {alphabet}. Rejected {sum(repairs.values())} "
          f"of {len(outcomes)} inputs. Every x flip repairs a rejection.")
    print("  Rejections by number of successful single-coordinate changes", dict(sorted(repairs.items())))


if __name__ == "__main__":
    check_graph()
    mod2, mod3 = check_branch(2), check_branch(3)
    total = 6 ** (2 * T)
    rejected = (2 ** (2 * T) - len(mod2)) * (3 ** (2 * T) - len(mod3))
    check(rejected == (total // 3 if T else 1), "joint endpoint counts")
    print(f"Across both full endpoint spaces, {rejected} of {total} pairs are rejected.")
    for alphabet in (2, 3):
        check_slice(mod2, mod3, alphabet)
