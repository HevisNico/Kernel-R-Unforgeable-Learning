#!/usr/bin/env python3
"""Finite tests for parallel word checks. Python 3.10+ and the neighbouring checker."""

from itertools import product
from random import Random

from check_semantic_proofs import products_a5


def check_trees(rng):
    mul = products_a5()
    inv = [row.index(0) for row in mul]

    def times(*letters):
        acc = 0
        for g in letters:
            acc = mul[acc][g]
        return acc

    def suffix(row, v):
        return times(*(base[u] for u in row[row.index(v) + 1:]))

    def increment(row, v, factor):
        s = suffix(row, v)
        return times(s, factor, inv[s])

    def evaluate(row, seed):
        return times(*(seed[u] for u in row))

    def solve(row, v, goal, seed):
        i = row.index(v)
        left = times(*(seed[u] for u in row[:i]))
        right = times(*(seed[u] for u in row[i + 1:]))
        return times(inv[left], goal, inv[right])

    triples = list(product(range(2), repeat=3))
    pairs = [(a, b) for a, b in product(range(60), repeat=2) if mul[a][b] != mul[b][a]]
    comparisons = solved = rows_tested = 0
    positions = set()
    for a, b in rng.sample(pairs, 120):
        comm = times(a, b, inv[a], inv[b])
        assert comm
        root = tuple(rng.sample(range(3), 3))
        rows = [root]
        next_free = 3
        outward = {}
        for v in range(21):
            outward[v] = []
            for _ in range(3):
                row = tuple(rng.sample((v, next_free, next_free + 1), 3))
                next_free += 2
                rows.append(row)
                outward[v].append(row)
                positions.add((v < 3, row.index(v)))
        assert len(rows) == 64 and next_free == 129
        base = [rng.randrange(60) for _ in range(next_free)]
        background = [evaluate(row, base) for row in rows]
        words = []
        for x, y, t in triples:
            # Split the word as (a^x b^y), (a^-x b^-y), identity.
            pieces = [(a if x else 0, b if y else 0),
                      (inv[a] if x else 0, inv[b] if y else 0), (0, 0)]
            seed = base.copy()
            for v, piece in zip(root, pieces):
                delta = increment(root, v, times(*piece))
                seed[v] = mul[seed[v]][delta]
                s = suffix(root, v)
                for row in outward[v]:
                    p = suffix(row, v)
                    children = [row[(row.index(v) + j) % 3] for j in (1, 2)]
                    for u, g in zip(children, reversed(piece)):
                        factor = times(inv[p], s, inv[g], inv[s], p)
                        seed[u] = mul[seed[u]][increment(row, u, factor)]
            planted = [evaluate(row, seed) for row in rows]
            assert planted[1:10] == background[1:10]
            goal = mul[background[0]][comm if t else 0]
            assert (planted[0] != goal) == (t != x * y)
            word = [goal] + planted[1:]
            words.append(word)
            # Recover every internal value from the prescribed nonroot rows.
            recovered = [None] * 21 + base[21:]
            for v in reversed(range(21)):
                values = {solve(row, v, word[rows.index(row)], recovered) for row in outward[v]}
                assert len(values) == 1
                recovered[v] = values.pop()
                solved += 1
            assert recovered == seed
            assert (evaluate(root, recovered) == goal) == (t == x * y)
            comparisons += 1
        for column in zip(*words):
            sensitive = {
                j for i in range(len(triples)) for j in range(3)
                if column[i] != column[i ^ (1 << (2 - j))]
            }
            assert len(sensitive) <= 1
            rows_tested += 1
    assert len(positions) == 6
    print("Tree inputs:", comparisons, "row tables:", rows_tested, "values recovered:", solved)


def check_boundary():
    # A cycle models adjacency off the punctured set. Markers at multiples
    # of three touch separate trees. Exhaust changes and the least integral
    # error count allowed by rigidity after resetting the isolated vertices.
    size = 15
    marked = set(range(0, size, 3))
    adjacent = [{(v - 1) % size, (v + 1) % size} for v in range(size)]
    tight = reset_needed = 0
    for mask in range(1 << size):
        changed = {i for i in range(size) if mask >> i & 1}
        isolated = {i for i in changed if not adjacent[i] & changed}
        remaining = changed - isolated
        used = set()
        for v in remaining & marked:
            u = min(adjacent[v] & changed)
            assert u in remaining and not used & {v, u}
            used.update((v, u))
        errors = 3 * len(isolated) + (len(remaining) + 1) // 2
        hit = len(changed & marked)
        assert hit <= errors
        tight += hit == errors and hit > 0
        reset_needed += hit > (len(changed) + 1) // 2
    assert tight and reset_needed
    print("Boundary subsets:", 1 << size, "tight:", tight, "needing extra charge:", reset_needed)


def check_graph():
    # Check every affine subspace contained in two AND graphs by growing
    # affine spans inside the set of sixteen graph points.
    graph = set()
    for x, y in product(range(4), repeat=2):
        graph.add((x << 4) | (y << 2) | (x & y))
    spaces = {frozenset([x]) for x in graph}
    frontier = spaces.copy()
    while frontier:
        space = frontier.pop()
        origin = min(space)
        for v in graph - space:
            larger = space | {x ^ origin ^ v for x in space}
            if larger <= graph and larger not in spaces:
                spaces.add(larger)
                frontier.add(larger)
    assert max(map(len, spaces)) == 4
    assert all(len({v >> 2 for v in space}) == len(space) for space in spaces)
    # Violation probability on every nonempty affine set in a single triple.
    cube = set(range(8))
    count = 0
    for mask in range(1, 256):
        points = {p for p in cube if mask >> p & 1}
        base = min(points)
        if any((u ^ v ^ base) not in points for u, v in product(points, repeat=2)):
            continue
        d = len(points).bit_length() - 1
        bad = sum((p & 1) != ((p >> 2) & (p >> 1)) for p in points)
        assert 4 * bad >= len(points) * (d - 1)
        count += 1
    assert count == 51
    print("Affine subspaces in the two-check graph:", len(spaces), "single-triple sets:", count)


# Integer coefficients on 1, omega, omega^2, omega^3 where omega^4 = -1.
ONE = (1, 0, 0, 0)
ZERO = (0, 0, 0, 0)


def phase(value, exponent):
    out = [0] * 4
    for j, a in enumerate(value):
        sign, k = divmod((j + exponent) % 8, 4)
        out[k] = -a if sign else a
    return tuple(out)


def add(u, v):
    return tuple(a + b for a, b in zip(u, v))


def mul(u, v):
    out = ZERO
    for i, a in enumerate(u):
        out = add(out, phase(tuple(a * b for b in v), i))
    return out


def inner(u, v):
    assert u.keys() == v.keys()
    total = ZERO
    for key, (a, b, c, d) in u.items():
        total = add(total, mul((a, -d, -c, -b), v[key]))
    return total


def branch(vector, r):
    # Apply sqrt(2) times (7) to the first three bits and the last bit.
    # Place the retained pair just before the new catalyst.
    out = {}
    for key, value in vector.items():
        a, b, c = key[:3]
        s = key[-1]
        x, y, z = s ^ b, s ^ a, s ^ a ^ b
        h = (a & b) ^ z
        assert x + y + z == s + 2 * h
        exponent = 1 - 2 * r + 4 * r * h - 2 * c + 4 * c * (z ^ r)
        target = key[3:-1] + (x, y, z)
        out[target] = add(out.get(target, ZERO), phase(value, exponent))
    return out


def check_transfer(rng):
    # Complete matrix test of the two branches together, without rounding.
    bits = list(product(range(2), repeat=4))
    columns = []
    for key in bits:
        basis = {k: ONE if k == key else ZERO for k in bits}
        columns.append({(r, k): z for r in range(2) for k, z in branch(basis, r).items()})
    for i, col in enumerate(columns):
        for j, other in enumerate(columns):
            assert inner(col, other) == (add(ONE, ONE) if i == j else ZERO)
    # Check target phases and inner products against entangled test vectors.
    checks = 0
    for n in range(1, 4):
        inputs = list(product(range(2), repeat=3 * n))
        target = {
            k: phase(ONE, 4 * sum(k[j] * k[j + 1] * k[j + 2] for j in range(0, 3 * n, 3)))
            for k in inputs
        }
        vector = {k: tuple(rng.randint(-3, 3) for _ in range(4)) for k in inputs}
        # Direct unnormalized Fourier sum over the last bit of every triple.
        graph = [k for k in inputs if all(k[j] * k[j + 1] == k[j + 2]
                                        for j in range(0, 3 * n, 3))]
        for t in inputs:
            coef = sum(
                (-1) ** sum(a * b for a, b in zip(t[2::3], u[2::3]))
                for u in graph if (u[::3], u[1::3]) == (t[::3], t[1::3])
            )
            assert target[t] == (coef, 0, 0, 0)
        expected = inner(target, vector)
        for _ in range(n + 1):
            expected = add(expected, expected)  # catalyst norm squared and n raw maps
        total = ZERO
        for outcomes in product(range(2), repeat=n):
            def run(v):
                current = {k + (s,): phase(z, s) for k, z in v.items() for s in range(2)}
                for r in outcomes:
                    current = branch(current, r)
                return current

            goal = run(target)
            factor = ONE
            for _ in range(n):
                factor = add(phase(factor, 1), phase(factor, -1))
            assert len(goal) == 2 ** (2 * n + 1)
            assert all(z == phase(factor, sum(k)) for k, z in goal.items())
            total = add(total, inner(goal, run(vector)))
            checks += len(goal)
        assert total == expected
    print("Combined-map Gram entries:", len(columns) ** 2, "output amplitudes:", checks)


if __name__ == "__main__":
    random = Random(501216)
    check_trees(random)
    check_boundary()
    check_graph()
    check_transfer(random)
