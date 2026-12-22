"""Exact finite tests for the two line-graph constructions.

Check local accounting by edge pairs, graph covers by permutations, and
the first-moment arithmetic. No simulation of a graphing is involved.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb, factorial

from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching


def prototype(radius):
    # An address is local to one copy except on the glued last level.
    ids = {}

    def vertex(copy, address):
        label = (copy if len(address) < radius else None, address)
        return ids.setdefault(label, len(ids))

    edges = {}
    for copy in range(10):
        layer = [()]
        for level in range(radius):
            children = []
            for address in layer:
                for digit in range(9 if address else 10):
                    child = address + (digit,)
                    children.append(child)
                    e = tuple(sorted((vertex(copy, address), vertex(copy, child))))
                    assert e[0] != e[1] and e not in edges
                    edges[e] = copy
            layer = children
    return edges


def incident_list(edges):
    incident = defaultdict(list)
    for e in edges:
        for v in e:
            incident[v].append(e)
    assert set(incident) == set(range(len(incident)))
    assert all(len(es) == 10 for es in incident.values())
    return incident


def permutations(incident):
    # Orient an Euler tour, then extract five disjoint perfect matchings.
    n = len(incident)
    remaining = [list(incident[v]) for v in range(n)]
    seen, arcs = set(), set()
    stack = [0]
    while stack:
        v = stack[-1]
        if not remaining[v]:
            stack.pop()
            continue
        e = remaining[v].pop()
        if e not in seen:
            seen.add(e)
            w = sum(e) - v
            arcs.add((v, w))
            stack.append(w)
    assert len(arcs) == n*5
    expected = Counter({v: 5 for v in range(n)})
    for side in (0, 1):
        assert Counter(e[side] for e in arcs) == expected
    ports = [set() for _ in range(n)]
    for _ in range(5):
        row, col = zip(*sorted(arcs))
        graph = csr_matrix(([1]*len(row), (row, col)), shape=(n, n))
        perm = maximum_bipartite_matching(graph, perm_type="column").tolist()
        assert sorted(perm) == list(range(n))
        for v, w in enumerate(perm):
            arcs.remove((v, w))
            ports[v].add(w)
            ports[w].add(v)
    assert not arcs
    for v in range(n):
        assert ports[v] == {sum(e)-v for e in incident[v]}


def accounting(labels, incident, tiles):
    # Every block must be a tree of edges, checked without the cut formula.
    blocks = defaultdict(list)
    for e, label in labels.items():
        blocks[label].append(e)
    for edges in blocks.values():
        sub = defaultdict(set)
        for v, w in edges:
            sub[v].add(w)
            sub[w].add(v)
        visited, todo = set(), [edges[0][0]]
        while todo:
            v = todo.pop()
            if v not in visited:
                visited.add(v)
                todo.extend(sub[v] - visited)
        assert len(visited) == len(sub) == 1+len(edges)

    boundary = Counter()
    u = defect = cuts = 0
    singleton_groups = set()
    for v, incident_edges in incident.items():
        sizes = Counter(labels[e] for e in incident_edges)
        if len(sizes) == 10:
            singleton_groups.add(v)
        u += sum(r-1 for r in sizes.values())
        defect += sum((r-1)*(10-r) for r in sizes.values())
        for e, f in combinations(incident_edges, 2):
            if labels[e] != labels[f]:
                boundary[labels[e]] += 1
                boundary[labels[f]] += 1
                cuts += 1
    m, count = len(labels), len(blocks)
    assert u == m-count
    assert 2*cuts == 8*m + 10*count + defect
    for label, edges in blocks.items():
        assert boundary[label] >= 8*len(edges)+10
        if tiles:
            assert boundary[label] == 8*len(edges)+10
    for (v, w), label in labels.items():
        if v in singleton_groups and w in singleton_groups:
            assert len(blocks[label]) == 1
    if tiles:
        assert defect == 0 and count == 10
    else:
        assert defect > 0
    return Fraction(cuts, m)


def reduced_words(depth):
    # Complete the five partial left translations on the finite word ball.
    letters = [i for i in range(-5, 6) if i]
    words = [()]
    layer = words[:]
    for _ in range(depth):
        layer = [(s,)+w for w in layer for s in letters if not w or s != -w[0]]
        words.extend(layer)
    ids = {w: i for i, w in enumerate(words)}
    assert len(ids) == 1 + 10*sum(9**j for j in range(depth))
    steps = {}
    for s in range(1, 6):
        images, gaps = [], []
        for v, w in enumerate(words):
            sw = w[1:] if w and w[0] == -s else (s,)+w
            images.append(ids.get(sw))
            if images[-1] is None:
                gaps.append(v)
        spare = sorted(set(range(len(words))) - set(images))
        for v, i in zip(gaps, spare, strict=True):
            images[v] = i
        assert sorted(images) == list(range(len(words)))
        inverse = [0]*len(words)
        for v, i in enumerate(images):
            inverse[i] = v
        steps[s], steps[-s] = images, inverse
    for target, word in enumerate(words):
        v = 0
        for s in reversed(word):
            v = steps[s][v]
        # Distinguishing a permutation from the identity suffices for
        # fixed-point freeness in the group's left regular action.
        assert v == target
    print(f"PASS  {len(words)-1} nonempty reduced words of length <= {depth}")


def pairing():
    # H(1/3) + 10 [(2/3)log(2/3) - (1/6)log(1/3)].
    # Six times this expression is 36 log 2 - 24 log 3.
    assert 2**36 < 3**24
    for n in (30, 60, 120, 240):
        a, b = 10*n//3, 20*n//3
        prob = Fraction(1)
        for i in range(a):
            prob *= Fraction(b-i, a+b-2*i-1)
        assert prob == Fraction(2**a*factorial(b)*factorial((a+b)//2),
                                factorial((b-a)//2)*factorial(a+b))
        assert comb(n, n//3)*prob < 1
    assert Fraction(29, 72) - Fraction(5, 150) > Fraction(1, 3)
    print("PASS  independent-set first moment and deletion margin")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for radius in (1, 2, 3):
        m = 10*sum(9**j for j in range(radius))
        labels = prototype(radius)
        assert Counter(labels.values()) == {j: m for j in range(10)}
        incident = incident_list(labels)
        permutations(incident)
        cost = accounting(labels, incident, True)
        assert cost == 4 + Fraction(5, m)
        # Replacing one complete tile by singletons would still give defect zero.
        # Split off one leaf edge from each tile instead, and retain every
        # remaining subtree. At the leaf end all ten groups are singletons.
        for tile in range(10):
            e = next(e for e, t in labels.items() if t == tile and
                     any(len({labels[f] for f in incident[v]}) == 10 for v in e))
            labels[e] = tile+10
        assert accounting(labels, incident, False) > cost
        print(f"PASS  R={radius}, {len(incident)} vertices, {len(labels)} edges, "
              f"five permutations, two partitions, tile cost {cost}")
    reduced_words(5)
    pairing()


if __name__ == "__main__":
    main()
