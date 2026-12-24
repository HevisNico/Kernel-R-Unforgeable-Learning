"""Integer checks for Few edits, many unmatched neighbourhoods, Python 3.10+.

Represent vertex sets by integers and graphs by tuples of neighbour masks.
The checks concern finite ingredients only. See README.md for coverage.
"""
from functools import cache
from fractions import Fraction
from itertools import combinations, permutations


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


def whole(g):
    return (1 << len(g)) - 1


def edges(g, a):
    return sum((g[i] & a).bit_count() for i in vertices(a)) // 2


def grow(g, a, r, inside):
    for _ in range(r):
        old = a
        for v in vertices(old):
            a |= g[v] & inside
        if a == old:
            break
    return a


@cache
def balls(g, r):
    return tuple(grow(g, 1 << v, r, whole(g)) for v in range(len(g)))


def components(g, a):
    while a:
        piece = grow(g, a & -a, len(g), a)
        yield piece
        a ^= piece


def x_value(g, a):
    return sum(max(0, (g[v] & a).bit_count() - 2) for v in vertices(a))


@cache
def pruned(g, t):
    if not t:
        return whole(g)
    a = pruned(g, t - 1)
    return sum(1 << i for i in vertices(a) if (g[i] & a).bit_count() >= 2)


@cache
def stats(g):
    parts = tuple(components(g, whole(g)))
    rank = edges(g, whole(g)) - len(g) + len(parts)
    return len(parts), rank


@cache
def small(g, limit):
    all_small = cyclic = 0
    for c in components(g, whole(g)):
        if c.bit_count() <= limit:
            all_small |= c
            if edges(g, c) >= c.bit_count():
                cyclic |= c
    return all_small, cyclic.bit_count()


@cache
def marks(g, k):
    """Three separate directions reaching layer k inside a tree ball."""
    result = 0
    for v, a in enumerate(balls(g, k)):
        if edges(g, a) != a.bit_count() - 1:
            continue
        outer = a ^ balls(g, k - 1)[v]
        arms = sum(bool(c & outer) for c in components(g, a ^ (1 << v)))
        if arms >= 3:
            result |= 1 << v
    return result


def success(g, h, r):
    good = 0
    for v, (a, b) in enumerate(zip(balls(g, r), balls(h, r))):
        if a == b and all(not ((g[i] ^ h[i]) & a) for i in vertices(a)):
            good |= 1 << v
    return good


def check_graph(g):
    n = len(g)
    d = max(2, max(x.bit_count() for x in g))
    _, rank = stats(g)
    for t in range(n + 1):
        a = pruned(g, t)
        c = len(tuple(components(g, a)))
        assert edges(g, a) - a.bit_count() + c == rank
        x = x_value(g, a)
        assert 2 * rank - 2 * c <= x
        assert (x - 2 * rank) * (t + 1) <= 2 * n  # (4)
    cases = 0
    for k in range(1, n + 1):
        j = marks(g, k)
        nearby = [grow(g, j, s, whole(g)) for s in range(3)]
        for a in range(1, 1 << n):
            if a.bit_count() > k:
                continue
            cut = sum((g[i] & ~a).bit_count() for i in vertices(a))
            assert (a & j).bit_count() <= cut
            for s, region in enumerate(nearby):
                assert (a & region).bit_count() <= 2 * (d + 1)**s * cut  # (3)
            cases += 1
    return cases


def check_pair(g, h, max_radius):
    n = len(g)
    d = max(2, max(x.bit_count() for x in g + h))
    f = tuple(x & y for x, y in zip(g, h))
    cg, bg = stats(g)
    ch, bh = stats(h)
    cf, bf = stats(f)
    ug, uh = cf - cg, cf - ch
    edits = sum((x ^ y).bit_count() for x, y in zip(g, h)) // 2
    assert edits == bg + bh - 2 * bf + ug + uh  # (5)
    full = success(g, h, n)
    for limit in range(1, n + 1):
        region, tg = small(g, limit)
        _, th = small(h, limit)
        assert (region & ~full).bit_count() <= limit * (ug + 2 * uh) + tg + th
    positive = 0
    for r in range(1, max_radius + 1):
        good = success(g, h, r)
        assert full & ~good == 0
        for k in range(r):
            s = r - k - 1
            j = marks(g, k + 1)
            live = pruned(f, k)
            used = j & grow(g, good, s, whole(g))
            for v in vertices(used):
                assert live & (1 << v) and (f[v] & live).bit_count() >= 3
            matched = good & grow(g, j, s, whole(g))
            assert matched.bit_count() <= (d + 1)**s * x_value(f, live)  # (6)
            positive += bool(matched)
    return positive


def examples():
    # Longer arms give genuine tests of pruning beyond the five-vertex set.
    for depth in (2, 3):
        edges_list = []
        for arm in range(3):
            start = 1 + arm * depth
            edges_list.append((0, start))
            edges_list.extend((i, i + 1) for i in range(start, start + depth - 1))
        yield graph(1 + 3 * depth, edges_list)
    yield graph(10, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6),
                     (2, 7), (3, 8), (3, 9)])


def transport_checks():
    """Page 12. Subdivide three generations below a branch point.
    Mark all branch points, including the last generation which represents
    the boundary of the displayed part of an infinite tree. Direct all
    edges towards each possible sink in turn.
    """
    cases = 0
    for pattern in range(4):
        rows = [[0]]
        depth = [0]
        links = []
        for k in range(1, 4):
            new_row = []
            for v in rows[-1]:
                for child in range(3 if k == 1 else 2):
                    steps = (1, 3, 1 + (child + v) % 3, 1 + (len(new_row) + k) % 3)
                    w = v
                    for _ in range(steps[pattern]):
                        z = len(depth)
                        depth.append(depth[w] + 1)
                        links.append((w, z))
                        w = z
                    new_row.append(w)
            rows.append(new_row)
        tree = graph(len(depth), links)
        branch = set().union(*rows)
        for sink in range(len(tree)):
            arrow = {sink: None}
            queue = [sink]
            for v in queue:
                for w in vertices(tree[v]):
                    if w not in arrow:
                        arrow[w] = v
                        queue.append(w)
            for k, row in enumerate(rows[1:], 1):
                for radius in range(1, 3 * k + 1):
                    if 3 * sum(depth[i] > radius for i in row) > len(row):
                        continue
                    received = 0
                    for sender in row:
                        v, remaining = sender, k
                        for _ in range(radius):
                            v = arrow[v]
                            if v is None:
                                break
                            remaining -= int(v in branch)
                            if remaining == 0:
                                received += int(v == 0)
                                break
                    assert received >= 2**(k - 1)
                    cases += 1
    print(f"Directed path counts on four trees. {cases} admissible cases.")


def constant_checks():
    for i in range(1, 1000):
        q = Fraction(i, 1000)
        x = 2 * q / (1 + q)
        v = 1 - (1 - x)**3
        assert 3 * x**2 - 2 * x**3 <= 2 * q * v
        assert 3 * x**3 <= 4 * q**2 * v
    for r in range(1, 1001):
        s = r // 25
        assert 50 * (r - 17 * s) >= 16 * r
        assert 50 * (s // 2 + 1) >= r
    print("Radius bounds. Rational inequalities at 999 q values and 1000 radii.")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are enabled.")
    types = pairs = cuts = positive = 0
    for n in range(1, 6):
        for g in representatives(n):
            types += 1
            cuts += check_graph(g)
            for h in labelled(n):
                pairs += 1
                positive += check_pair(g, h, 3)
    assert types == 52 and positive > 0
    print(f"Orders 1 to 5. {types} graph types and {pairs} relative labellings.")
    print(f"{cuts} boundary cases. {6 * pairs} branch tests, {positive} nonempty.")
    extras = extra_cuts = 0
    for g in examples():
        extra_cuts += check_graph(g)
        for i, j in combinations(range(len(g)), 2):
            h = list(g)
            h[i] ^= 1 << j
            h[j] ^= 1 << i
            check_pair(g, tuple(h), 5)
            extras += 1
        assert check_pair(g, g, 5) > 0
        extras += 1
    print(f"Three deeper trees. {extra_cuts} boundary cases and {extras} pairs.")
    print("All checks of (3)-(6) and the small-component estimate passed.")
    transport_checks()
    constant_checks()
    p = Fraction(10, 19)
    x = (2 * p - 1) / p
    assert x == p * (1 - (1 - x)**2)
    assert x**3 == Fraction(1, 1000) and 1 - (1 - x)**3 == Fraction(271, 1000)
    print(f"At p = {p}, x = {x}, e = {x**3}, v = {1 - (1 - x)**3}.")


if __name__ == "__main__":
    main()
