"""One more request than available writers. All tests are satisfiable."""
from itertools import combinations


def sizes(d, colors=None):
    """Choose multiplicities for the published score, independently of k."""
    r = d-1 if colors is None else colors
    if not 2 <= r < d:
        raise ValueError('Need 2 <= colors < rows')
    u = 1 << max(0, 5-r)
    h = max(12, 64//u+1, d + 32//u+1)
    h += h % 2
    length = 10
    while 4*length*(length-1) <= 16*(h + d-1):
        length += 2
    return h, length


def bridges(colors, steps):
    """Consecutive endpoints share a complete graph on colors-1 other rows."""
    if steps < 2 or colors < 2:
        raise ValueError('Use at least two links and two colors')
    edges = [(0, steps)]
    n = steps+1
    for j in range(steps):
        block = range(n, n+colors-1)
        edges.extend(combinations(block, 2))
        edges.extend((u, v) for u in (j, j+1) for v in block)
        n += colors-1
    return n, tuple(edges)


def family(k, d=3, answer=1, colors=None, edges=None):
    """Variable 1 is the mark. The truth of literal m is forced on the test graphs."""
    if k < 1 or answer not in (0, 1):
        raise ValueError('Bad group count or bit')
    r = d-1 if colors is None else colors
    links = tuple(combinations(range(d), 2)) if edges is None else tuple(edges)
    h, length = sizes(d, r)
    m, s = (1 if answer else -1), 2
    clauses = [(-s, m)]

    def pad(x, start, size):
        private = tuple(range(start, start + size))
        clauses.extend((x, i, j) for i, j in combinations(private, 2))
        for i in range(0, size, 2):
            a, b, c, e = (private[(i+j) % size] for j in range(4))
            clauses.append((-a, -b, c, e))

    pad(-m, 3, 6)
    pad(s, 9, length)
    n = 8 + length
    triggers, tickets = [], []
    for _ in range(k):
        columns = []
        for j in range(r):
            column = tuple(range(n+1, n+d+1))
            n += d
            columns.append(column)
            clauses.extend((-column[i], -column[j]) for i, j in links)
        for _ in range(h):
            z, p = n+1, n+2
            n += 2
            triggers.append(z)
            tickets.append(p)
            clauses.append((-z, p))
            clauses.extend((-z, *row) for row in zip(*columns))
    # A cycle with diameters connects the ticket variables across groups.
    count = len(tickets)
    for i, p in enumerate(tickets):
        clauses.append((-p, -tickets[(i+1) % count]))
        if i < count//2:
            clauses.append((-p, -tickets[i+count//2]))
    return clauses + [(s, *triggers)]


def compile_three(clauses):
    """Use private chains and repeat the last literal in short clauses."""
    n = max(abs(x) for c in clauses for x in c)
    triples, recipe = [], []
    for c in clauses:
        while len(c) > 3:
            n += 1
            triples.append((c[0], c[1], n))
            recipe.append(c[:2])
            c = (-n, *c[2:])
        triples.append(c + (c[-1],) * (3 - len(c)))
    return n, triples, recipe


def witness(n, recipe, d, answer, colors=None):
    """Build the independent reference word only after asking the reader."""
    last = 8 + sizes(d, colors)[1]
    word = [0, answer] + [1]*(last-1) + [0]*(n - len(recipe) - last)
    for row in recipe:
        word.append(int(not any(word[abs(x)] == (x > 0) for x in row)))
    assert len(word) == n + 1
    return word


def cycle_with_copies(m, pieces=1):
    """Use the repository's 11-row control at m=5. Optionally join a chain."""
    if m < 5 or m % 2 == 0:
        raise ValueError('Need an odd cycle of length at least five')
    n = 2*m+1
    edges = {(v, (v+1) % m) for v in range(m)}
    edges.update((v, m+(v+j) % m) for j in (-1, 1) for v in range(m))
    edges.update((2*m, m+v) for v in range(m))
    if pieces > 1:
        edges.remove((0, 1))
        half = tuple(edges)
        joint = 0
        for _ in range(pieces-1):
            def rename(x):
                return x+n-1 if x else joint
            edges.update((rename(x), rename(y)) for x, y in half)
            joint = n
            n += 2*m
        edges.add((1, joint))
    return n, tuple(sorted(edges))
