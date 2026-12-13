"""One additional experiment. Certify forced equalities before forgetting a cut."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(1, str(Path(__file__).resolve().parents[2] / 'abstentions'))
from color_floor import color_floor


def row_graph(rows, clash):
    """Use connected conflict components as possible color labels."""
    options = {u for row in rows for u in row}
    label = {}
    count = 0
    for u in sorted(options):
        if u in label:
            continue
        label[u] = count
        todo = [u]
        while todo:
            for v in clash[todo.pop()]:
                if v in options and v not in label:
                    todo.append(v)
                    label[v] = count
        count += 1
    edges = {i: set() for i in range(len(rows))}
    if count < len(rows):
        for i, j in combinations(edges, 2):
            if all(label[x] != label[y] or y in clash[x] for x in rows[i] for y in rows[j]):
                edges[i].add(j)
                edges[j].add(i)
    return edges, count


def forced(g, count, a, b, side):
    """Different colors would give a coloring after adding the edge."""
    members = set(side)
    if a == b or a not in members or b not in members or not members <= set(g):
        return False
    part = {x: g[x] & members for x in members}
    part[a].add(b)
    part[b].add(a)
    return color_floor(part)[0] > count


def reachable(g, start, skip=None):
    """Distances in an unweighted graph, optionally omitting one vertex."""
    dist, todo = {start: 0}, [start]
    for v in todo:
        for u in g[v]:
            if u != skip and u not in dist:
                todo.append(u)
                dist[u] = dist[v]+1
    return dist


def find_collision(rows, clash):
    """Try each closing edge. Keep equality along a path of separating vertices."""
    g, count = row_graph(rows, clash)
    for a in g:
        for b in sorted(g[a]):
            if b <= a:
                continue
            h = {u: set(vs) for u, vs in g.items()}
            h[a].remove(b)
            h[b].remove(a)
            dist = reachable(h, a)
            if b not in dist:
                continue
            pivots = [v for v in h if v not in (a, b) and b not in reachable(h, a, v)]
            if not pivots:
                continue
            path = [a, *sorted(pivots, key=dist.get), b]
            pieces = []
            for u, v in zip(path, path[1:]):
                inside = reachable(h, u, v).keys() & reachable(h, v, u).keys()
                side = tuple(sorted(inside | {u, v}))
                if not forced(g, count, u, v, side):
                    break
                pieces.append(side)
            else:
                return tuple(path), tuple(pieces)
    return None


def verify_collision(rows, clash, certificate):
    """The verifier needs the equalities and closing edge only."""
    path, pieces = certificate
    g, count = row_graph(rows, clash)
    return (len(path) >= 3 and len(pieces) == len(path)-1
            and path[-1] in g.get(path[0], set())
            and all(forced(g, count, u, v, side)
                    for u, v, side in zip(path, path[1:], pieces)))
