#!/usr/bin/env python3
"""Check the local width of small inconsistent oriented flow systems.

Run with Python 3.9+ using only the standard library:
    python3 -B width.py

An edge u -> v contributes -z at u and +z at v, with z in F_p. For an
inconsistent charge vector, the predicted width over F_q, q != p, is the
largest bag size of an optimal path decomposition of the line graph.

This finite test builds the span of violating cylinder indicators directly
over F_q. It uses no Fourier characters or field extensions. Separately it
enumerates vertex orders of the original graph and edge orders for vertex
separation in the line graph. Enumeration is exponential, and the checks
do not establish the theorem for arbitrary graphs or fields.
"""

from collections import Counter
from itertools import combinations, permutations, product


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def order_width(n, edges):
    """Minimum maximum union of the two cuts adjacent to a vertex step."""
    best = len(edges)
    for order in permutations(range(n)):
        before = set()
        old_cut = set()
        peak = 0
        for v in order:
            before.add(v)
            cut = {i for i, (a, b) in enumerate(edges)
                   if (a in before) != (b in before)}
            peak = max(peak, len(old_cut | cut))
            old_cut = cut
        best = min(best, peak)
    return best


def line_graph_bag_size(edges):
    """Pathwidth plus one by vertex separation, with zero for no edges."""
    if not edges:
        return 0
    m = len(edges)
    neighbors = [{j for j in range(m) if i != j and set(edges[i]) & set(edges[j])}
                 for i in range(m)]
    best = m
    for order in permutations(range(m)):
        prefix = set()
        peak = 0
        for i in order:
            prefix.add(i)
            live = sum(bool(neighbors[j] - prefix) for j in prefix)
            peak = max(peak, live)
        best = min(best, 1 + peak)
    return best


class Span:
    """Sparse row elimination modulo a prime. Packed bit sets for F_2."""

    def __init__(self, q):
        self.q = q
        self.rows = {}

    def contains(self, positions, insert=False):
        """Reduce a 0/1 row, optionally adding it to the span."""
        q = self.q
        if q == 2:
            bits = sum(1 << j for j in positions)
            while bits:
                pivot = bits.bit_length() - 1
                if pivot not in self.rows:
                    if insert:
                        self.rows[pivot] = bits
                    return False
                bits ^= self.rows[pivot]
            return True

        row = dict.fromkeys(positions, 1)
        while row:
            pivot = max(row)
            c = row[pivot]
            if pivot not in self.rows:
                if insert:
                    inv = pow(c, -1, q)
                    self.rows[pivot] = {i: (a*inv) % q for i, a in row.items()}
                return False
            for i, a in self.rows[pivot].items():
                r = (row.get(i, 0) - c*a) % q
                if r:
                    row[i] = r
                else:
                    row.pop(i)
        return True


def direct_width(edges, charge, p, q):
    """Least support size giving the constant 1, or None if absent.

    For a subset S of the edges, partition all assignments by restriction
    to S. A cell indicator is a valid term precisely when some vertex
    equation fails on every assignment in the cell. These indicators span
    all admissible functions on S, by expansion in the point basis on S.
    """
    m = len(edges)
    words = list(product(range(p), repeat=m))
    failures = []
    for z in words:
        residual = [-x for x in charge]
        for (u, v), value in zip(edges, z):
            residual[u] -= value
            residual[v] += value
        failures.append(sum(1 << v for v, r in enumerate(residual) if r % p))

    span = Span(q)
    for w in range(m+1):
        for support in combinations(range(m), w):
            cells = {}
            for j, z in enumerate(words):
                key = tuple(z[i] for i in support)
                cells.setdefault(key, []).append(j)
            for cell in cells.values():
                common = failures[cell[0]]
                for j in cell[1:]:
                    common &= failures[j]
                    if not common:
                        break
                if common:
                    span.contains(cell, insert=True)
        if span.contains(range(len(words))):
            return w
    return None


# One representative of each connected simple graph on at most four
# vertices. The extra examples include longer paths and cycles, and a
# pair of parallel edges. Edge directions need not agree with an ordering.
CASES = (
    ("isolated", 1, ()),
    ("edge", 2, ((1, 0),)),
    ("path-3", 3, ((0, 1), (2, 1))),
    ("triangle", 3, ((0, 1), (1, 2), (2, 0))),
    ("path-4", 4, ((0, 1), (1, 2), (3, 2))),
    ("star", 4, ((0, 1), (2, 0), (0, 3))),
    ("cycle-4", 4, ((0, 1), (1, 2), (3, 2), (3, 0))),
    ("paw", 4, ((0, 1), (2, 1), (2, 0), (0, 3))),
    ("diamond", 4, ((0, 1), (2, 1), (2, 0), (3, 0), (1, 3))),
    ("K4", 4, ((0, 1), (2, 1), (2, 0), (3, 0), (1, 3), (3, 2))),
    ("path-6", 6, ((0, 1), (1, 2), (3, 2), (3, 4), (5, 4))),
    ("cycle-5", 5, ((0, 1), (1, 2), (3, 2), (3, 4), (0, 4))),
    ("K2,3", 5, ((0, 2), (0, 3), (4, 0), (2, 1), (1, 3), (4, 1))),
    ("parallel", 2, ((0, 1), (1, 0))),
)


def check_graph(n, edges):
    check(all(0 <= u < n and 0 <= v < n and u != v for u, v in edges), edges)
    reached = {0}
    for _ in range(n-1):
        for u, v in edges:
            if u in reached or v in reached:
                reached.update((u, v))
    check(len(reached) == n, "disconnected test graph")


def charges(n, p):
    if n <= 3:
        yield from product(range(p), repeat=n)
    else:
        yield (1,) + (0,)*(n-1)
        # Nonzero total and several nonzero charges, including -1.
        yield (p-1, 1, p-1) + (0,)*(n-3)


def main():
    counts = Counter()
    print("Graph         edges   vertex order   pw(line)+1   direct width")
    for name, n, edges in CASES:
        check_graph(n, edges)
        width = order_width(n, edges)
        predicted = line_graph_bag_size(edges)
        check(width == predicted, (name, width, predicted))
        observed = set()
        for p, q in ((2, 3), (2, 5), (3, 2), (3, 5)):
            for b in charges(n, p):
                inconsistent = bool(sum(b) % p)
                result = direct_width(edges, b, p, q)
                expected = predicted if inconsistent else None
                check(result == expected, (name, p, q, b, result, expected))
                counts[p, q, inconsistent] += 1
                if inconsistent:
                    observed.add(result)
        check(observed == {predicted}, (name, observed))
        print(f"{name:12} {len(edges):6} {width:14} {predicted:12} {observed.pop():14}")

    print("Checks by (symbol prime, coefficient prime)")
    for p, q in sorted({(p, q) for p, q, _ in counts}):
        print(f"  ({p}, {q})  {counts[p, q, True]} inconsistent,"
              f" {counts[p, q, False]} consistent")
    # Negative controls for the hypothesis on the characteristic.
    triangle = ((0, 1), (1, 2), (2, 0))
    check(line_graph_bag_size(triangle) == 3, "triangle prediction")
    for p in (2, 3):
        check(direct_width(triangle, (1, 0, 0), p, p) == 2, ("same characteristic", p))
    print("Same-characteristic controls on the triangle gave width 2 instead of 3.")
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
