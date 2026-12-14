#!/usr/bin/env python3
"""Finite checks for relative rank and local decoding. Python 3.10+, standard library.

Letters are 1 through n. Write -i for the inverse of i. These tests exercise
the deterministic lemmas on small instances. Probability estimates for
growing n require the proofs in the accompanying note.
"""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random
from typing import Callable, NamedTuple


class FoldResult(NamedTuple):
    rank: int
    image_rank: int
    marked: set[int]
    decoded: set[int]
    contains: Callable[[tuple[int, ...]], bool]
    charged: int
    image_loops: list[tuple[int, ...]]


def inv(word):
    return tuple(-i for i in reversed(word))


def simple_regular(n, rng):
    if n % 3 or n < 6:
        raise ValueError("n must be a multiple of three and at least six.")
    bag = list(range(1, n + 1)) * 4
    while True:
        rng.shuffle(bag)
        rows = [tuple(bag[i:i + 3]) for i in range(0, len(bag), 3)]
        supports = {frozenset(e) for e in rows}
        if len(supports) == len(rows) and all(len(e) == 3 for e in supports):
            return rows


def folded(n, rows, extra=(), rng=None):
    """Fold the two stars and the extra paths, tracking the image of B.

    A directed edge (source, label, target, old) has old=True when it is
    the image of an edge of the original graph B. A fold may have to pay
    for merging two vertices of B. Record the corresponding letters.
    """
    # The base is 0. P_x and Q_x have IDs x and n+x.
    # All vertices added for the auxiliary words have larger IDs.
    top = 2 * n
    edges = [(0, x, x, True) for x in range(1, n + 1)]
    edges += [(n + x, x, 0, True) for x in range(1, n + 1)]
    edges += [(a, b, n + c, True) for a, b, c in rows]
    for w in extra:
        src = 0
        for i, x in enumerate(w):
            if i + 1 == len(w):
                dst = 0
            else:
                top += 1
                dst = top
            edges.append((src, x, dst, False) if x > 0 else (dst, -x, src, False))
            src = dst
    parent = list(range(top + 1))
    marked = set()
    paid = 0

    def root(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def ranks():
        full = len(edges) - len(set(map(root, range(top + 1)))) + 1
        part = sum(e[3] for e in edges) - len(set(map(root, range(2 * n + 1)))) + 1
        return full, part

    start = sum(bool(w) for w in extra)
    assert ranks() == (len(rows) + start, len(rows))
    while True:
        if rng is not None:
            rng.shuffle(edges)
        seen = {}
        conflict = None
        for i, (p, x, q, _) in enumerate(edges):
            for src, label, dst in ((root(p), x, root(q)), (root(q), -x, root(p))):
                key = (src, label)
                if key in seen:
                    j, v = seen[key]
                    conflict = (i, j, dst, v)
                    break
                seen[key] = (i, dst)
            if conflict is not None:
                break
        if conflict is None:
            break
        i, j, a, b = conflict
        full, part = ranks()
        # Class representatives are minima, so IDs up to 2*n meet B.
        internal = edges[i][3] and edges[j][3]
        charge = not internal and a != b and max(a, b) <= 2 * n
        if charge:
            paid += 1
            marked.update(1 + (v - 1) % n for v in (a, b) if v != 0)
        parent[max(a, b)] = min(a, b)
        edges[j] = (*edges[j][:3], edges[i][3] or edges[j][3])
        edges.pop(i)
        new_full, new_part = ranks()
        assert 0 <= new_full - new_part <= full - part - int(charge)
    assert paid <= start and len(marked) <= 2 * paid
    full, part = ranks()
    transitions = {}
    for p, x, q, _ in edges:
        p, q = root(p), root(q)
        transitions[p, x] = q
        transitions[q, -x] = p

    def has(word):
        pos = root(0)
        for x in word:
            pos = transitions.get((pos, x))
            if pos is None:
                return False
        return pos == root(0)

    decoded = {v for v in range(1, n + 1) if has((v,))}
    assert all(has(w) for w in (*rows, *extra))
    # The simulation also has to hold on a generating set for the image
    # of B. Use the original star paths as representatives of its vertices.
    rep = {root(0): ()}
    for x in range(1, n + 1):
        rep.setdefault(root(x), (x,))
        rep.setdefault(root(n + x), (-x,))
    image_loops = [
        rep[root(p)] + (x,) + inv(rep[root(q)])
        for p, x, q, old in edges if old
    ]
    assert all(has(w) for w in image_loops)
    return FoldResult(full, part, marked, decoded, has, paid, image_loops)


def elementary_closure(rows, pins):
    """Close the overlap rows under the two rules in the rank proof."""
    sets = list(map(set, rows))
    chosen = set()
    for i, j in combinations(range(len(rows)), 2):
        if len(sets[i] & sets[j]) >= 2:
            chosen.update((i, j))
    while True:
        u = set(pins).union(*(sets[i] for i in chosen))
        fringe = [i for i, e in enumerate(sets) if i not in chosen and u & e]
        more = {i for i in fringe if len(sets[i] & u) >= 2}
        for i, j in combinations(fringe, 2):
            if (sets[i] & sets[j]) - u:
                more.update((i, j))
        if not more:
            return chosen, u
        chosen |= more


def core(rows, chosen, pins):
    keep = set(chosen)
    while True:
        deg = Counter(x for i in keep for x in rows[i] if x not in pins)
        remove = {i for i in keep if any(deg[x] == 1 for x in rows[i])}
        if not remove:
            return keep
        keep -= remove


def check_pins(n, rows, pins, stats):
    chosen, u = elementary_closure(rows, pins)
    rest = [w for i, w in enumerate(rows) if i not in chosen]
    erased = [tuple(x for x in w if x not in u) for w in rest]
    # Build the shortened words on the stars with no middle edges.
    assert folded(n, [], erased).rank == len(erased)
    c = core(rows, chosen, pins)
    local = [rows[i] for i in c]
    given = [(v,) for v in pins]
    rank = folded(n, rows, given).rank
    local_rank = folded(n, local, given).rank
    assert rank == local_rank + len(rows) - len(c)
    stats["host and pin-set pairs"] += 1
    stats["pairs with exterior rows"] += bool(rest)
    stats["pairs with a nonempty core"] += bool(c)
    # For small cores, check expansion before applying the rank estimate.
    if len(c) <= 8:
        if all(
            10 * len(set().union(*part)) >= 19 * k
            for k in range(1, len(c) + 1)
            for part in combinations(local, k)
        ):
            # eta = 1/10 gives a defect bound of (1/2 + 1/16) times the pin count.
            assert 16 * (len(rows) + len(pins) - rank) <= 9 * len(pins)
            stats["cores with verified expansion"] += 1
    return len(rows) + len(pins) - rank


def check_words(n, rows, extra, rng, stats):
    ext = folded(n, rows, extra, rng)
    # Every decoded letter must also be reachable with just the marked pins.
    larger = folded(n, rows, [(v,) for v in ext.marked])
    assert ext.decoded <= larger.decoded
    assert all(larger.contains(word) for word in ext.image_loops)
    assert ext.rank >= ext.image_rank >= len(ext.decoded)
    if not extra:
        return
    stats["auxiliary word extensions"] += 1
    stats["charged identifications"] += ext.charged
    stats["auxiliary words of length at least 20"] += sum(len(w) >= 20 for w in extra)


def check_excess(n, rows, stats):
    """Extract subgraphs with positive excess from a regular host."""
    g = {x: set() for x in range(1, n + 1 + len(rows))}
    for i, row in enumerate(rows):
        v = n + 1 + i
        for x in row:
            g[v].add(x)
            g[x].add(v)
    roots = []
    used = set()
    for x in range(1, n + 1):
        if not (used & g[x]):
            used |= g[x]
            roots.append(x)
    assert 9 * len(roots) >= n
    for h in range(1, n // 9 + 1):
        chosen = roots[:h]
        parent = {k: None for k in chosen}
        radius = 1 + ((n + h - 1) // h - 1).bit_length()
        frontier = chosen
        for _ in range(radius):
            fresh = []
            for v in frontier:
                for w in sorted(g[v]):
                    if w not in parent:
                        parent[w] = v
                        fresh.append(w)
            frontier = fresh
        other = [(a, b) for a in parent for b in sorted(g[a])
                 if a < b and b in parent and parent[b] != a and parent[a] != b]
        assert len(other) >= 2 * h
        nodes = set(chosen)
        for link in other[:2 * h]:
            for v in link:
                while v not in nodes:
                    nodes.add(v)
                    v = parent[v]
        t = [rows[v - n - 1] for v in nodes if v > n]
        support = set().union(*t)
        assert 2 * len(t) - len(support) >= h and len(t) <= 4 * h * radius
        rank = folded(n, rows, [(v,) for v in support]).rank
        assert 2 * (len(rows) + len(support) - rank) - len(support) >= h
        stats["excess certificates"] += 1


def check_group(stats):
    """Check commutator coverage and the child-row masks in A5."""

    def even(g):
        return sum(x > y for i, x in enumerate(g) for y in g[i + 1:]) % 2 == 0

    group = [g for g in permutations(range(5)) if even(g)]
    index = {x:i for i, x in enumerate(group)}
    tab = [[index[tuple(g[h[i]] for i in range(5))] for h in group] for g in group]
    rev = [line.index(0) for line in tab]
    letters = range(len(group))
    assert len(group) == 60

    def times(*args):
        value = 0
        for x in args:
            value = tab[value][x]
        return value

    assert len({times(x, y, rev[x], rev[y]) for x in letters for y in letters}) == 60
    # The three word pieces have product one.
    a, b = 17, 23
    pieces = (a, b, rev[times(a, b)])
    for position in range(3):
        pairs = set()
        for x, y in product(letters, repeat=2):
            # Fix the left and right masks of the parent at 37 and 41.
            if position == 0:
                left, right = [37, rev[41], rev[x]], [41, x, y]
            elif position == 1:
                left, right = [x, 37, rev[41]], [rev[37], 41, y]
            else:
                left, right = [x, y, 37], [rev[y], rev[37], 41]
            val = [times(left[i], pieces[i], right[i]) for i in range(3)]
            assert times(*val) == times(left[0], right[2])
            pairs.add(tuple(v for i, v in enumerate(val) if i != position))
        assert len(pairs) == 60**2
        stats["A5 child mask pairs"] += len(pairs)


def check_moments():
    # On a two-row path over S3 the two endpoints are jointly independent
    # of the pair of outputs. Each prediction reads the other output only
    # for some values of its first observation.
    group = list(permutations(range(3)))
    mul = [[group.index(tuple(g[h[i]] for i in range(3))) for h in group] for g in group]
    joint = Counter()
    for a, b, c, d, e in product(range(6), repeat=5):
        y = mul[mul[a][b]][c]
        z = mul[mul[c][d]][e]
        fa = mul[y][z] if y % 2 else y
        fe = mul[z][y] if z % 2 else z
        joint[a == fa, e == fe] += 1
    assert [joint[x, y] for x, y in product((False, True), repeat=2)] == [
        25 * 6**3, 5 * 6**3, 5 * 6**3, 6**3]
    return 6**5


def main():
    if not __debug__:
        raise SystemExit("These checks require assertions. Run Python without -O.")
    rng = Random(501209)
    stats = Counter()
    # Four-row counterexample from the J1 discussion in HOST-MAP.
    witness = [(1, 2, 3), (2, 3, 4), (4, 5, 6), (1, 5, 6)]
    for s, defect in [(set(), 0), ({1}, 1), ({4}, 1)]:
        assert check_pins(6, witness, s, stats) == defect
    # Trees, cycles, and pairs of overlapping rows.
    chain = [(2 * i + 1, 2 * i + 2, 2 * i + 3) for i in range(7)]
    for rows in (chain, chain + [(15, 16, 1)], [(1, 2, 4)] + chain, witness + chain[3:]):
        n = max(max(row) for row in rows)
        for k in range(4):
            for pins in combinations(range(1, n + 1), k):
                check_pins(n, rows, set(pins), stats)
    # The decoding rate on a path approaches two letters per pin.
    for t in (1, 2, 3, 5, 12, 24):
        rows = [(2 * i + 1, 2 * i + 2, 2 * i + 3) for i in range(t)]
        n = 2 * t + 1
        raw = [(1,)] + [(2 * i + 2,) for i in range(t)]
        assert len(folded(n, rows, raw).decoded) == n
        assert check_pins(n, rows, set(range(1, n + 1)), stats) == t
        # Recover an isolated erased row from a long word.
        erased = (n + 1, n + 2, n + 3)
        word = rows[0] * 9 + erased + inv(rows[-1]) * 4
        w = raw + [word]
        result = folded(n + 3, rows, w, rng)
        assert result.contains(erased) and len(result.decoded) == n
        assert result.rank == n + 1
        check_words(n + 3, rows + [erased], w, rng, stats)
    for n in (9, 15, 30, 60):
        for _ in range(4):
            rows = simple_regular(n, rng)
            stats["regular hosts"] += 1
            check_excess(n, rows, stats)
            for k in range(4):
                pins = set(rng.sample(range(1, n + 1), k))
                check_pins(n, rows, pins, stats)
            for _ in range(6):
                a, b, c = rng.sample(range(1, n + 1), 3)
                words = [
                    (a, -b),
                    (c,),
                    rng.choice(rows) * 6 + (a, b) + inv(rng.choice(rows)) * 4,
                    tuple(rng.choice((-1, 1)) * rng.randint(1, n) for _ in range(21)),
                ]
                check_words(n, rows, words, rng, stats)
    check_group(stats)
    stats["S3 seeds for the joint success test"] = check_moments()
    for key, value in stats.items():
        print(f"{key} = {value}")
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
