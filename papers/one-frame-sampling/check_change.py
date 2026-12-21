#!/usr/bin/env python3
"""Finite checks for Keeping the next change possible. Python 3.10+."""

from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random


def check(ok, where):
    if not ok:
        raise ArithmeticError(where)


def reserves(graph, cap):
    """Least reserves by (1). Here cap+1 represents infinity."""
    r = [0]*len(graph)
    while True:
        new = []
        for menus in graph:
            best = cap+1
            for menu in menus:
                need = max(max(m, c+r[y]) if r[y] <= cap else cap+1
                           for y, c, m in menu)
                best = min(best, need)
            new.append(best)
        if new == r:
            return r
        check(all(a <= b for a, b in zip(r, new)), "monotone reserves")
        r = new


def viable_pairs(graph, cap):
    """Independent deletion on every pair of mode and integer balance."""
    viable = set(product(range(len(graph)), range(cap+1)))
    while True:
        kept = set()
        for x, b in viable:
            for menu in graph[x]:
                if all(b >= m and (y, min(cap, b-c)) in viable for y, c, m in menu):
                    kept.add((x, b))
                    break
        if kept == viable:
            return viable
        viable = kept


def check_graph(graph, cap):
    r = reserves(graph, cap)
    pairs = {(x, b) for x, need in enumerate(r) for b in range(need, cap+1)}
    check(pairs == viable_pairs(graph, cap), "expanded safety game")
    return r


def triangle(costs):
    costs = iter(costs)
    graph = []
    for x in range(3):
        menu = []
        for y in range(3):
            if y != x:
                c = next(costs)
                menu.append((y, c, max(c, 0)))
        graph.append([menu])
    return graph


def energy():
    check(check_graph(triangle([2, 2, -2, 0, -2, 0]), 2) == [2, 0, 0], "recovery")
    check(check_graph(triangle([2, 2, -1, 0, -2, 0]), 7) == [8, 8, 8], "drain")
    count = 0
    for costs, cap in product(product((-1, 0, 1), repeat=6), range(4)):
        check_graph(triangle(costs), cap)
        count += 1
    rng = Random(21122026)
    for _ in range(500):
        graph = []
        for x in range(5):
            targets = [y for y in range(5) if y != x]
            actions = []
            for y in targets:
                support = {y}
                if rng.random() < .25:
                    support.add(rng.choice(targets))
                edges = []
                for z in sorted(support):
                    c = rng.randrange(-3, 4)
                    edges.append((z, c, max(0, c)+rng.randrange(2)))
                actions.append(edges)
            # Every offered pair must have disjoint possible modes.
            graph.append([a+b for a, b in combinations(actions, 2)
                          if {e[0] for e in a}.isdisjoint(e[0] for e in b)])
        check_graph(graph, rng.randrange(1, 9))
    print(f"Reserve and deletion tests agree on {count} triangles and 500 generated games")


def ring_step(m, x, direction):
    """0, 1, 2 denote A, B, C. Return the required command and next state."""
    z, s = x
    if direction == -1:
        return "L", ((z-1) % 3, s)
    command = "R1" if (z, s) == (0, 0) else "R0"
    return command, ((z+1) % 3, (s+(z == 0)) % m)


def ring_record(m, directions):
    x = (0, 0)
    record = []
    for direction in directions:
        command, y = ring_step(m, x, direction)
        record.append((x[0], command, y[0]))
        x = y
    return record, x


def hidden_settings():
    witnesses = 0
    for m in range(2, 17):
        states = list(product(range(3), range(m)))
        # A controller must separate different future command requirements
        # at a common position. Refine the partition until it is stable.
        classes = {x: x[0] for x in states}
        while True:
            labels = {}
            refined = {}
            for x in states:
                signature = (classes[x],)
                for direction in (-1, 1):
                    cmd, y = ring_step(m, x, direction)
                    signature += (cmd, classes[y])
                refined[x] = labels.setdefault(signature, len(labels))
            if len(labels) == len(set(classes.values())):
                break
            classes = refined
        check(len(labels) == 3*m, "distinct future requirements")
        for loops in (0, 1, 10, 100):
            trip = [-1]+[-1, 1]*loops+[1]
            observations, ends = set(), set()
            for j in range(m):
                laps = [1]*(3*j)+[-1]*(3*(m-1-j))
                record, x = ring_record(m, laps+trip)
                observations.add((len(record), tuple(record[-len(trip):])))
                ends.add(x)
                witnesses += 1
            check(len(observations) == 1, "same time and recent observations")
            check(ends == {(0, j) for j in range(m)}, "all settings at A")
    print(f"Hidden settings: 2..16 values separated, {witnesses} equal-time paths checked")


def period(w):
    return next(d for d in range(1, len(w)+1) if w[d:] == w[:-d])


def exact_graph(q, length, h):
    edges = {}
    for w in product(range(q), repeat=length):
        p = period(w)
        m = 1+h//p
        block = w[:p]
        marked = block == min(block[i:]+block[:i] for i in range(p))
        for phase in range(m):
            dest = []
            for a in range(q):
                special = p <= h and a == block[length % p]
                new_phase = (phase+marked) % m if special else 0
                dest.append((w[1:]+(a,), new_phase))
            edges[w, phase] = dest
    return edges


def exact_windows():
    cases = modes = paths = 0
    for q, limit in ((2, 8), (3, 6), (4, 5)):
        for length in range(1, limit+1):
            for h in range(1, length+1):
                if length < 2*h-2:
                    continue
                edges = exact_graph(q, length, h)
                expected = q**length+sum(q**d for d in range(1, h+1))
                check(len(edges) == expected, "mode count")
                for x, dest in edges.items():
                    check(len(set(dest)) == q, "distinct actions")
                    for a, y in enumerate(dest):
                        check(y in edges and y[0] == x[0][1:]+(a,), "word shift")
                    frontier = [x]
                    for _ in range(h):
                        frontier = [y for z in frontier for y in edges[z]]
                        check(x not in frontier, "early return")
                        paths += len(frontier)
                modes += len(edges)
                cases += 1
    print(f"Exact windows: {cases} graphs, {modes} modes, {paths} paths of length 1..h")


def noisy_reader_step(x, a, doubled):
    """Update from pages 11-12. Double the symbols 0,...,doubled-1."""
    w, phase = x
    shifted = w[1:]+(a,)
    if shifted != w:
        return shifted, 0
    if a < doubled:
        return w, 1-phase
    if len(w) == 1:
        return (0,), 1
    return (int(a == 0),)+w[1:], 0


def stationary(rows):
    """Solve balance equations for a uniform choice among each row's edges."""
    n = len(rows)
    q = len(rows[0])
    mat = [[Fraction(0)]*(n+1) for _ in range(n)]
    for i, row in enumerate(rows):
        mat[i][i] += q
        for j in row:
            mat[j][i] -= 1
    mat[-1] = [Fraction(1)]*(n+1)
    for i in range(n):
        k = next(k for k in range(i, n) if mat[k][i])
        mat[i], mat[k] = mat[k], mat[i]
        pivot = mat[i][i]
        mat[i] = [v/pivot for v in mat[i]]
        for k in range(n):
            if k != i and mat[k][i]:
                factor = mat[k][i]
                mat[k] = [v-factor*u for v, u in zip(mat[k], mat[i])]
    pi = [row[-1] for row in mat]
    check(min(pi) >= 0 and sum(pi) == 1, "stationary law")
    check(all(sum(pi[i]*row.count(j) for i, row in enumerate(rows)) == q*pi[j]
              for j in range(n)), "balance")
    return pi


def error_rate(q, length, doubled):
    # Keep the true window separately for scoring. Never pass it to the update.
    start = (0,)*length
    states = [((start, 0), start)]
    index = {states[0]: 0}
    rows = []
    pos = 0
    while pos < len(states):
        x, truth = states[pos]
        dest = [noisy_reader_step(x, a, doubled) for a in range(q)]
        check(len(set(dest)) == q and x not in dest, "mandatory change")
        row = []
        for a, y in enumerate(dest):
            pair = y, truth[1:]+(a,)
            if pair not in index:
                index[pair] = len(states)
                states.append(pair)
            row.append(index[pair])
        rows.append(row)
        pos += 1
    check(len({x for x, _ in states}) == q**length+doubled, "reader modes")
    pi = stationary(rows)
    return sum(p for p, ((report, _), truth) in zip(pi, states) if report != truth)


def approximate_windows():
    cases = 0
    for q, limit in ((2, 4), (3, 3), (4, 2)):
        for length in range(1, limit+1):
            for doubled in range(int(length == 1), q+1):
                measured = error_rate(q, length, doubled)
                check(measured == Fraction(q-doubled, (q+1)*q**length), "mean error")
                cases += 1
    print(f"Sharp mean error attained in {cases} exact stationary calculations")


def all_triangles():
    # The update must send the two inputs to the two other modes.
    options = [list(permutations(y for y in range(3) if y != x)) for x in range(3)]
    best = count = 0
    for rules in product(*options):
        pi = stationary(rules)
        for reader in product(range(2), repeat=3):
            success = sum(pi[x]/2 for x, a in product(range(3), range(2))
                          if reader[rules[x][a]] == a)
            best = max(best, success)
            count += 1
    check(count == 64 and best == Fraction(5, 6), "all triangles")
    print(f"All {count} three-mode rule and reader pairs: maximum accuracy {best}")


if __name__ == "__main__":
    energy()
    hidden_settings()
    exact_windows()
    approximate_windows()
    all_triangles()
    print("All checks passed.")
