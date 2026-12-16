#!/usr/bin/env python3
"""Check the forbidden triples and the constructive side of the trace classification.

Run with Python 3.10+ and assertions enabled. Only the standard library and
the sibling check_dependencies.py are needed. Integer words are read from
the most significant bit to the least significant bit, oldest gate first.
"""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import re

from check_dependencies import legal_pair, rank_count, realize

if not __debug__:
    raise RuntimeError("Run without -O so that the checks are active.")


def endpoints(edges):
    return sorted({v for e in edges for v in e})


def compress(edges):
    """Keep the original order and remove gates outside the support."""
    vertices = endpoints(edges)
    return tuple(sorted((vertices.index(i), vertices.index(j)) for i, j in edges))


def masks(r, edges):
    graph = [(1 << j) - 1 for j in range(r)]
    for i, j in edges:
        assert 0 <= i < j < r
        graph[j] &= ~(1 << (j - i - 1))
    return tuple(graph)


def indices(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low


def longest(graph):
    """Exact maximum by independent-set search, independent of the Lean covers.

    Incompatible pairs are edges of the conflict graph. Components add.
    For a vertex v, either discard v or keep it and discard its neighbours.
    At a leaf some optimum takes the leaf in preference to its neighbour.
    """
    n = 1 << len(graph)
    neighbours = [0] * n
    for b, a in combinations(range(n), 2):
        if not legal_pair(a, b, graph):
            neighbours[a] |= 1 << b
            neighbours[b] |= 1 << a

    @lru_cache(maxsize=None)
    def solve(s):
        if not s:
            return 0
        component = 0
        frontier = s & -s
        while frontier:
            low = frontier & -frontier
            frontier ^= low
            component |= low
            frontier |= neighbours[low.bit_length() - 1] & s & ~component
        if component != s:
            return solve(component) | solve(s ^ component)

        def degree(i):
            return (s & neighbours[i]).bit_count()

        leaf = min(indices(s), key=degree)
        if degree(leaf) <= 1:
            return (1 << leaf) | solve(s & ~(neighbours[leaf] | (1 << leaf)))
        v = max(indices(s), key=degree)
        without = s ^ (1 << v)
        take = (1 << v) | solve(without & ~neighbours[v])
        leave = solve(without)
        return max(take, leave, key=int.bit_count)

    word_set = solve((1 << n) - 1)
    solve.cache_clear()
    return sorted(indices(word_set), reverse=True)


def valid(graph, words):
    return all(a > b and legal_pair(a, b, graph) for a, b in combinations(words, 2))


def triples():
    """Classify all triples of omissions up to order-preserving relabelling."""
    bad = set()
    for r in range(3, 7):
        total = count = 0
        for edges in combinations(combinations(range(r), 2), 3):
            if len(endpoints(edges)) != r:
                continue
            total += 1
            graph = masks(r, edges)
            words = longest(graph)
            assert valid(graph, words)
            if len(words) <= 1 << (r - 1):
                bad.add(edges)
                count += 1
            else:
                assert len(words) == (1 << (r - 1)) + (1 << (r - 4))
        print(f"{r} endpoints: {count} of {total} triples at or below half")
    assert len(bad) == 46
    return bad


def compare_lean(bad):
    """Check that the formal certificates cover exactly the computed triples."""
    lean = Path(__file__).resolve().parents[3] / "lean" / "FischPoly.lean"
    source = lean.read_text(encoding="utf-8").split("private def certificates :", 1)[1]
    source = source.split("private theorem certificates_ok", 1)[0]
    rows = re.findall(r"^  -- (\d-\d  \d-\d  \d-\d)\n  \(\[([0-9,]+)\],", source, re.M)
    found = set()
    for label, code in rows:
        edges = tuple(tuple(map(int, e.split("-"))) for e in label.split())
        assert tuple(map(int, code.split(","))) == masks(len(endpoints(edges)), edges)[::-1]
        found.add(edges)
    assert len(rows) == len(found) and found == bad
    print("All 46 Lean mask lists agree with the independent search.")


def centres(edges):
    """Return all possible second centres b, after removing isolated vertices."""
    v = len(endpoints(edges))
    assert compress(edges) == edges
    incoming = [set() for _ in range(v)]
    for i, j in edges:
        incoming[j].add(i)
    return [b for b in range(1, v)
            if all(not incoming[j] for j in range(b))
            and all(len(incoming[j]) == 1 and incoming[j] <= {0, b}
                    for j in range(b + 1, v))]


def schedule(r, edges):
    """Construct an extremal list for every pattern with more than half the cube."""
    if not edges:
        return list(reversed(range(1 << r)))
    vertices = endpoints(edges)
    reduced = compress(edges)
    if reduced == ((0, 1), (2, 3)):
        local = {4 * x + y for x in (3, 2, 0) for y in (3, 2, 0)}
    else:
        v = len(vertices)
        b = centres(reduced)[0]
        bit = 1 << (v - b - 1)
        first = 1 << (v - 1)
        local = {x for x in range(1 << v) if bool(x & first) == bool(x & bit)}
        extra = first | sum(1 << (v - j - 1) for i, j in reduced if i == 0 and j > b)
        local.add(extra)
        if (0, b) not in reduced:
            local.add(((1 << v) - 1) ^ extra)

    def project(x):
        y = 0
        for i in vertices:
            y = 2 * y + ((x >> (r - 1 - i)) & 1)
        return y

    return [x for x in reversed(range(1 << r)) if project(x) in local]


def avoiding(r, bad):
    """Generate precisely the sets with no forbidden triple, pruning supersets."""
    pairs = list(combinations(range(r), 2))
    n = len(pairs)
    # A third edge k is illegal if some two already selected edges i,j forbid it.
    banned = [[0] * n for _ in range(n)]
    for i, j, k in combinations(range(n), 3):
        if compress((pairs[i], pairs[j], pairs[k])) in bad:
            banned[i][j] |= 1 << k

    def visit(chosen, remaining):
        yield tuple(pairs[i] for i in chosen)
        while remaining:
            low = remaining & -remaining
            remaining ^= low
            j = low.bit_length() - 1
            rest = remaining
            for i in chosen:
                rest &= ~banned[i][j]
            yield from visit(chosen + [j], rest)

    yield from visit([], (1 << n) - 1)


def check_schedules(bad):
    schedules = compared = 0
    for r in range(1, 8):
        half = 1 << (r - 1)
        count = 0
        for edges in avoiding(r, bad):
            reduced = compress(edges)
            if len(edges) >= 3:
                assert centres(reduced)
            graph = masks(r, edges)
            words = schedule(r, edges)
            assert valid(graph, words)
            if reduced == ((0, 1), (2, 3)):
                assert len(words) == 9 << (r - 4)
            else:
                assert len(words) == half + (half >> len(edges)) == rank_count(graph)
            assert len(words) > half
            if r <= 5:
                assert len(longest(graph)) == len(words)
                compared += 1
            count += 1
        schedules += count
        print(f"r={r}: {count} schedules above half")
    print(f"{schedules:,} schedules checked, {compared:,} compared with exact search")


def check_example():
    graph = masks(6, ((0, 3), (1, 5), (2, 4)))
    witness = [63, 62, 61, 60, 59, 58, 57, 56, 53, 46, 39, 38, 37, 36, 27, 26,
               23, 22, 21, 19, 18, 17, 14, 13, 12, 10, 9, 8, 5, 4, 1, 0]
    assert rank_count(graph) == 36 and valid(graph, witness)
    assert len(longest(graph)) == len(witness) == 32
    assert all(realize(graph, witness, j) == j for j in range(32))
    print("Six-gate example: earlier bound 36, exact maximum 32")


if __name__ == "__main__":
    forbidden = triples()
    compare_lean(forbidden)
    check_schedules(forbidden)
    check_example()
    print("All local trace checks passed.")
