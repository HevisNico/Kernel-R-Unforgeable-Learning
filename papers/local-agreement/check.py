"""Finite checks for Can one bijection match the local views? Python 3.10+.

All checks use integers. They exercise deterministic parts of the proof.
They cannot certify the local random construction or the limiting claims.
"""
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph(n, edges):
    adj = [0] * n
    for v, w in edges:
        adj[v] |= 1 << w
        adj[w] |= 1 << v
    return tuple(adj)


def labelled(n):
    edges = list(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        yield graph(n, (edges[i] for i in vertices(mask)))


def representatives(n):
    seen = set()
    for adj in labelled(n):
        if adj in seen:
            continue
        yield adj
        edges = [(i, j) for i in range(n) for j in vertices(adj[i]) if j > i]
        for p in permutations(range(n)):
            seen.add(graph(n, ((p[i], p[j]) for i, j in edges)))


def ball(g, v, r, inside):
    reached = 1 << v
    for _ in range(r):
        old = reached
        for w in vertices(old):
            reached |= g[w] & inside
        if reached == old:
            break
    return reached


def cut(g, a, inside):
    return sum((g[v] & inside & ~a).bit_count() for v in vertices(a))


def same_induced(g, h, a):
    return all(not ((g[v] ^ h[v]) & a) for v in vertices(a))


def successes(g, h, r):
    whole = (1 << len(g)) - 1
    count = 0
    for v in range(len(g)):
        b = ball(g, v, r, whole)
        count += b == ball(h, v, r, whole) and same_induced(g, h, b)
    return count


def expansion_checks():
    """Section 5. A can be any intersection with a preimage component.
    Taking K = |A| tests the strongest threshold allowed for this pair.
    """
    graphs = cases = nonempty = 0
    for n in range(1, 6):
        for g in representatives(n):
            graphs += 1
            d = max(2, max(x.bit_count() for x in g))
            for w in range(1, 1 << n):
                sets = [a for a in range(1, 1 << n) if a & w == a]
                for a in sets:
                    k = a.bit_count()
                    # Exact minimum of cut(B) / |B|, without floating point.
                    p, q = d, 1
                    for b in sets:
                        m = b.bit_count()
                        if m <= k:
                            c = cut(g, b, w)
                            if c * q < p * m:
                                p, q = c, m
                    if p == 0:
                        continue
                    for r in (1, 2, 3):
                        count = sum(not (ball(g, v, r, w) & ~a) for v in vertices(a))
                        assert count * (q * d + p) ** r <= k * (q * d) ** r
                        cases += 1
                        nonempty += count > 0
    assert graphs == 52 and nonempty
    print(f"Expansion: {graphs} graph types, {cases} positive-threshold tests, "
          f"{nonempty} with a nonempty interior.")


def matching_checks():
    """Section 4 with the identity bijection. Labelling H in all ways
    covers all relative bijections. Enumerate partial matches recursively.
    """
    pairs = matches = 0
    for n in range(1, 5):
        whole = (1 << n) - 1
        for g in representatives(n):
            for h in labelled(n):
                pairs += 1
                d = max(2, max(x.bit_count() for x in g + h))
                edits = sum((x ^ y).bit_count() for x, y in zip(g, h)) // 2
                failures = {r: n - successes(g, h, r) for r in (1, 2)}

                @lru_cache(None)
                def partitions(left):
                    # Return all partial partitions into common connected
                    # ordinary pieces, second-kind pieces and unmatched sites.
                    if not left:
                        return [((), ())]
                    first = left & -left
                    result = list(partitions(left ^ first))
                    block = left
                    while block:
                        if (block & first and same_induced(g, h, block)
                                and ball(g, first.bit_length() - 1, n, block) == block):
                            for ordinary, other in partitions(left ^ block):
                                result.append((ordinary + (block,), other))
                                result.append((ordinary, other + (block,)))
                        block = (block - 1) & left
                    return result

                for ordinary, other in partitions(whole):
                    matches += 1
                    union = sum(ordinary)
                    y = sum(other).bit_count()
                    unmatched = n - union.bit_count() - y
                    outgoing = []
                    bad = 0
                    for x in (g, h):
                        edges = set()
                        for block in ordinary:
                            for v in vertices(block):
                                for w in vertices(x[v] & ~block):
                                    edges.add((min(v, w), max(v, w)))
                                    bad |= 1 << v
                        outgoing.append(len(edges))
                    charge = max(outgoing)
                    u = union & ~bad
                    boundary = cut(g, u, whole) + cut(h, u, whole)
                    assert same_induced(g, h, u)
                    assert n - u.bit_count() <= y + unmatched + 4 * charge
                    assert boundary <= (2 + 8 * d) * charge
                    for r, count in failures.items():
                        assert count <= n - u.bit_count() + boundary * (d + 1) ** r
                    assert edits <= (d - 2) * y + d * unmatched + 2 * len(other) + 2 * charge
                partitions.cache_clear()
    print(f"Matching: {pairs} ordered graph pairs, {matches} partial matches.")


def cycle_checks():
    """Enumerate every labelled union of two 6-cycles, each exactly once."""
    n = 12
    whole = (1 << n) - 1
    g = graph(n, ((i, (i + 1) % n) for i in range(n)))
    original = {frozenset((i, (i + 1) % n)) for i in range(n)}

    def alternatives(group):
        root, *rest = sorted(group)
        for perm in permutations(rest):
            # Fix the least vertex and break reversal symmetry.
            if perm[0] > perm[-1]:
                continue
            order = (root,) + perm
            edges = [(v, order[(i + 1) % 6]) for i, v in enumerate(order)]
            h = graph(n, edges)
            # All the rooted one-balls here are paths on three vertices.
            failures = sum(g[v] != h[v] for v in order)
            common = sum(frozenset(e) in original for e in edges)
            yield failures, common

    seen = 0
    min_failures = min_edits = 2 * n
    for five in combinations(range(1, n), 5):
        first = 1 + sum(1 << v for v in five)
        second = list(alternatives(vertices(whole ^ first)))
        for x, a in alternatives(vertices(first)):
            for y, b in second:
                seen += 1
                min_failures = min(min_failures, x + y)
                min_edits = min(min_edits, 2 * (n - a - b))
    assert seen == comb(11, 5) * (factorial(5) // 2) ** 2
    assert min_failures == min_edits == 4
    print(f"Cycles: {seen} labelled alternatives, minimum {min_failures} failing roots "
          f"at radius one, minimum {min_edits} edge edits.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    cycle_checks()
    expansion_checks()
    matching_checks()
