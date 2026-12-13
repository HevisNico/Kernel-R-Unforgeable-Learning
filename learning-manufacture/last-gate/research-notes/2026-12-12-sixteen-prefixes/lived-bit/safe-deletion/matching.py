"""Perfect matching for the singleton and pair case. Python 3.10+, standard library."""

from collections import deque
from itertools import combinations


def has_perfect_matching(n, edges):
    """Edmonds' augmenting path algorithm on a simple graph with vertices 0 through n-1."""
    if n % 2:
        return False
    neighbours = [[] for _ in range(n)]
    for u, v in edges:
        neighbours[u].append(v)
        neighbours[v].append(u)
    mate = [-1] * n

    def augment(root):
        # The forest has one root. Only even-distance (outer) vertices enter the queue.
        base = list(range(n))
        parent = [-1] * n
        outer = [False] * n
        outer[root] = True
        queue = deque([root])

        def common_base(u, v):
            ancestors = set()
            while True:
                u = base[u]
                ancestors.add(u)
                if mate[u] == -1:
                    break
                u = parent[mate[u]]
            while base[v] not in ancestors:
                v = parent[mate[base[v]]]
            return base[v]

        def mark_path(u, child, stem, cycle):
            # Orient the alternating path so a later augmentation can cross the blossom.
            while base[u] != stem:
                cycle.update((base[u], base[mate[u]]))
                parent[u] = child
                child = mate[u]
                u = parent[child]

        while queue:
            u = queue.popleft()
            for v in neighbours[u]:
                if base[u] == base[v] or mate[u] == v:
                    continue
                if outer[v]:
                    # An edge between two outer vertices closes an odd cycle.
                    stem = common_base(u, v)
                    cycle = set()
                    mark_path(u, v, stem, cycle)
                    mark_path(v, u, stem, cycle)
                    for w in range(n):
                        if base[w] in cycle:
                            base[w] = stem
                            if not outer[w]:
                                outer[w] = True
                                queue.append(w)
                elif parent[v] == -1:
                    parent[v] = u
                    if mate[v] == -1:
                        # The free endpoint completes an augmenting path. Flip its edges.
                        while v != -1:
                            prev = parent[v]
                            next_vertex = mate[prev]
                            mate[prev], mate[v] = v, prev
                            v = next_vertex
                        return True
                    outer[mate[v]] = True
                    queue.append(mate[v])
        return False

    for u in range(n):
        if mate[u] == -1 and not augment(u):
            # A perfect matching would supply an augmenting path from every free vertex.
            return False
    return True


def cover_by_pairs(ports, supports):
    """Decide exact cover by singletons and pairs. Keep even the ports with no candidates."""
    index = {p: i for i, p in enumerate(sorted(ports))}
    n = len(index)
    edges = []
    for support in supports:
        if len(support) == 1:
            edges.append((index[next(iter(support))], n))
            n += 1
        elif len(support) == 2:
            p, q = support
            edges.append((index[p], index[q]))
        else:
            raise ValueError("Expected a singleton or pair")
    # Unused private vertices must be able to match each other.
    n += n % 2
    edges.extend(combinations(range(len(index), n), 2))
    return has_perfect_matching(n, edges)
