#!/usr/bin/env python3
"""Check the planar reduction on rotated, pinned products on a tetrahedron.

Integers are constants in A5. A tuple (j, sign) stands for the free label
of edge j or its inverse. Omitted nodes have no incident free edge. A pair
uv = k is represented by x at one endpoint and x^(-1) k at the other.
"""

from itertools import combinations, product
from random import Random

from constants import G, check, inv, mul, one


def times(a, b):
    return {mul[x][y] for x in a for y in b}


def possible(word):
    """Evaluate the sets of possible values from innermost pairs outwards."""
    stack, values = [], {one}
    for token in word:
        if isinstance(token, int):
            values = times(values, {token})
        elif stack and stack[-1][0][0] == token[0]:
            (edge, sign), before = stack.pop()
            check(sign == -token[1], "equal orientations")
            orbit = {mul[mul[g][x]][inv[g]] for x in values for g in G}
            values = times(before, orbit)
        else:
            stack.append((token, values))
            values = {one}
    check(not stack, "pairs crossed or a label was used once")
    return values


def reduce_rows(equations):
    """Glue different vertices along one live edge until every edge is a loop."""
    rows = [list(row) for row in equations]
    while True:
        where = {}
        join = None
        for i, row in enumerate(rows):
            for k, token in enumerate(row):
                if isinstance(token, tuple):
                    edge, sign = token
                    if edge in where and where[edge][0] != i:
                        j, l, other = where[edge]
                        check(sign == -other, "orientations do not cancel")
                        join = i, k, j, l
                        break
                    where[edge] = i, k, sign
            if join:
                break
        if not join:
            break
        i, k, j, l = join
        a, b = rows[i], rows[j]
        rows[j] = a[k+1:] + a[:k] + b[l+1:] + b[:l]
        del rows[i]
    # Check every component, including those after a failing component.
    return all([one in possible(row) for row in rows])


def direct(rows, edges):
    for xs in product(G, repeat=len(edges)):
        mapping = dict(zip(edges, xs))
        for row in rows:
            value = one
            for token in row:
                if isinstance(token, int):
                    y = token
                else:
                    y = mapping[token[0]]
                    if token[1] < 0:
                        y = inv[y]
                value = mul[value][y]
            if value != one:
                break
        else:
            return True
    return False


# Consistent rotations of the triangular faces of a tetrahedron.
FACES = [(0, 1, 2), (0, 3, 1), (0, 2, 3), (1, 3, 2)]
EDGES = list(combinations(range(4), 2))


def trial(rng, live, active, feasible):
    assignment = [rng.choice(G) for _ in EDGES]
    shifts = [rng.choice(G) for _ in EDGES]
    rows = []
    for i, f in enumerate(FACES):
        if i not in active:
            continue
        row = []
        val = one
        for u, v in zip(f, f[1:]+f[:1]):
            e = EDGES.index(tuple(sorted((u, v))))
            if e in live:
                if u < v:
                    row.append((e, 1))
                    y = assignment[e]
                else:
                    row.extend(((e, -1), shifts[e]))
                    y = mul[inv[assignment[e]]][shifts[e]]
            else:
                y = rng.choice(G)
                row.append(y)
            val = mul[val][y]
        row.append(inv[val] if feasible else rng.choice(G))
        k = rng.randrange(len(row))
        rows.append(row[k:]+row[:k])
    rng.shuffle(rows)
    result = reduce_rows(rows)
    if feasible:
        check(result, "lost a known filling")
    if len(live) <= 2:
        check(direct(rows, live) == result, "enumeration mismatch")
    return result


def main():
    rng = Random(173)
    count = brute = yes = 0
    for nodes in range(16):
        active = {i for i in range(4) if (nodes >> i) & 1}
        allowed = [e for e, (u, v) in enumerate(EDGES)
                   if all(i in active for i, f in enumerate(FACES) if u in f and v in f)]
        for bits in range(1 << len(allowed)):
            live = [e for i, e in enumerate(allowed) if (bits >> i) & 1]
            for feasible in (False, True):
                yes += trial(rng, live, active, feasible)
                brute += len(live) <= 2
                count += 1
    print(f"Tetrahedron: {count} systems, {yes} feasible, {brute} direct comparisons.")
    for nested in (True, False):
        for _ in range(12):
            a, b, c = rng.choices(G, k=3)
            row = ([(0, 1), a, (1, -1), b, (1, 1), c, (0, -1)] if nested else
                   [(0, 1), a, (0, -1), (1, -1), b, (1, 1), c])
            exact = set()
            for u, v in product(G, repeat=2):
                out = one
                for token in row:
                    if isinstance(token, tuple):
                        x = (u, v)[token[0]]
                        token = x if token[1] > 0 else inv[x]
                    out = mul[out][token]
                exact.add(out)
            check(exact == possible(row), "wrong set of possible values")
    print("All 24 nested or disjoint two-pair value sets agree with direct enumeration.")


if __name__ == "__main__":
    main()
