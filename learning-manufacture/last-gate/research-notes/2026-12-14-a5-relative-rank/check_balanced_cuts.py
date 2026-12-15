#!/usr/bin/env python3
"""Finite checks for the two balanced-cut notes. Python 3.10+, no packages."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, log, prod
from random import Random


def certificates():
    """Power comparisons and rational enclosures for the two entropy margins."""
    a, theta = F(9, 25), F(5, 8)
    left, right = F(11, 20), F(14, 25)
    for t, positive in [(left, True), (right, False)]:
        delta = ((3 + t) / 4) ** 15 - (3 * theta / (4 * a)) ** 9 * t**7
        assert delta > 0 if positive else delta < 0
    for lo, hi, u, v in [(left, right, 317, 677), (F(60), F(60), 895, 100)]:
        assert a**9 * hi**2 < F(u, 1000) ** 9
        assert theta**3 < F(v, 1000) ** 3 * ((3 + lo) / 4) ** 2
        assert u + v < 1000

    def series(x):
        # log x = 2 atanh((x-1)/(x+1)). Bound the tail geometrically.
        assert 1 <= x <= 2
        z = (x - 1) / (x + 1)
        low = 2 * sum(z**i / i for i in range(1, 41, 2))
        return low, low + 2 * z**41 / (41 * (1 - z**2))

    def bounds(x):
        x = F(x)
        k = 0
        while x > 2:
            x /= 2
            k += 1
        lo, hi = series(x)
        a2, b2 = series(F(2))
        return lo + k * a2, hi + k * b2

    h_low = bounds(3)[0] - F(2, 3) * bounds(2)[1]
    margin = bounds(59)[0] / 3 + F(5, 3) * h_low - F(3, 2) * bounds(F(40, 9))[1]
    error = (bounds(5900)[1] + 99 * bounds(F(100, 99))[1]) / 100
    assert margin > F(182, 1000)
    assert margin - F(4, 3) * error > F(53, 1000)
    print("Certified margins above 0.182 and 0.053")


def entropy(weights):
    return -sum(p * log(p) for p in weights if p)


def check_information(rng):
    # Test (4), including unequal W marginals, null fibres and disjoint supports.
    c, a, theta = 1.5, 9 / 25, 5 / 8

    def law(q):
        raw = [rng.choice([0, 0, 1, 2, 50]) for _ in range(4 * q)]
        if rng.randrange(2):
            raw = [0] * len(raw)
        raw[rng.randrange(len(raw))] += 1
        return [v / sum(raw) for v in raw]

    def deficit(P, q):
        rows = [sum(P[i : i + q]) for i in range(0, len(P), q)]
        return log(q) - entropy(P) + entropy(rows)

    tests = 0
    for q in (2, 59, 60):
        for _ in range(80):
            P, Q = law(q), law(q)
            for p in (0.01, 1 / 3, 0.5, 2 / 3, 0.99):
                M = [p * x + (1 - p) * y for x, y in zip(P, Q)]
                js = entropy(M) - p * entropy(P) - (1 - p) * entropy(Q)
                B = p * deficit(P, q) / 3 - (1 - p) * deficit(Q, q) - c * js
                upper = -c * (p * log(a) + (1 - p) * log(theta) + entropy([p, 1 - p]))
                assert B <= upper + 1e-10
                tests += 1
    print("Conditional information inequalities:", tests)


def multinomial(counts):
    return factorial(sum(counts)) // prod(factorial(i) for i in counts)


def check_types():
    """Unconditioned n=3, q=2, first two rows red. Count all error levels twice."""
    # Directly enumerate all slot assignments up to the labels on the four copies.
    direct = Counter()
    configurations = 0
    for first in combinations(range(12), 4):
        for second in combinations(sorted(set(range(12)) - set(first)), 4):
            slots = [1 if i in first else 2 if i in second else 4 for i in range(12)]
            rows = [slots[i] ^ slots[i + 1] ^ slots[i + 2] for i in range(0, 12, 3)]
            words = [sum((((r & z).bit_count() & 1) << i) for i, r in enumerate(rows))
                     for z in range(8)]
            for w in words:
                dx = Counter(((x ^ w) & 3).bit_count() for x in words)
                dy = Counter(((y ^ w) & 12).bit_count() for y in words)
                for i, u in dx.items():
                    for j, v in dy.items():
                        direct[i + j] += u * v
            configurations += 1
    assert configurations == multinomial([4, 4, 4]) == 34650
    assert sum(direct.values()) == configurations * 8**3

    # Independently enumerate vertex types of (x,y,w), with bits 4,2,1.
    # Each colour has two ordered rows. Compress their joint laws by the
    # number of occurrences of each label and the number of failed rows.
    def arrangements(labels, mask):
        result = Counter()
        for seq in product(labels, repeat=6):
            errors = sum(((seq[i] ^ seq[i + 1] ^ seq[i + 2]) & mask).bit_count() % 2
                         for i in (0, 3))
            result[tuple(seq.count(j) for j in labels), errors] += 1
        return result

    typed = Counter()
    for vertex in combinations_with_replacement(range(8), 3):
        labels = sorted(set(vertex))
        counts = [vertex.count(j) for j in labels]
        total = [4 * r for r in counts]
        weight = F(configurations * multinomial(counts), multinomial(total))
        red, blue = arrangements(labels, 5), arrangements(labels, 3)
        for (used, i), u in red.items():
            rest = tuple(r - t for r, t in zip(total, used))
            for j in range(3):
                typed[i + j] += weight * u * blue[rest, j]
    assert direct == typed
    print("Slot assignments:", configurations, "triple counts:", [direct[i] for i in range(5)])


def check_stars(rng):
    """Four maps g -> L g R in A5. A column is one centre letter."""
    perms = [p for p in permutations(range(5))
             if sum(p[i] > p[j] for i, j in combinations(range(5), 2)) % 2 == 0]
    assert len(perms) == 60
    index = {p: i for i, p in enumerate(perms)}
    mul = [[index[tuple(p[i] for i in r)] for r in perms] for p in perms]
    assert any(mul[i][j] != mul[j][i] for i, j in combinations(range(60), 2))
    G = range(60)
    valid = invalid = disagreements = contexts = 0
    # Exhaust both independent left translations on the first two rows.
    # The designated sides are 1 for row 0 and 0 for row 1.
    for sizes in [(12, 30, 30, 30), (30, 30, 60, 0), (60, 0, 28, 32)]:
        masks = [set(rng.sample(G, r)) for r in sizes]
        Ksum = Msum = 0
        base = []
        for _ in sizes:
            l, r = rng.randrange(60), rng.randrange(60)
            base.append([mul[mul[l][g]][r] for g in G])
        for a, b in product(G, repeat=2):
            maps = [[mul[a][x] for x in base[0]], [mul[b][x] for x in base[1]], *base[2:]]
            words = list(zip(*maps))
            patterns = [tuple(x in mask for x, mask in zip(word, masks)) for word in words]
            counts = Counter(patterns)
            K = sum(1 if any(s) and not all(s) else n for s, n in counts.items())
            M = sum(s[0] and not s[1] for s in patterns)
            assert K <= 60 - M + 4
            Ksum += K
            Msum += M
            contexts += 1
            if (60 * a + b) % 97:
                continue
            image = set(words)
            for g, j in product(G, repeat=2):
                U, V = words[g], words[j]
                u, v = patterns[g], patterns[j]
                active = [(U[i],) * int(u[i]) + (V[i],) * int(not v[i]) for i in range(4)]
                ok = all(len(pair) == 1 for pair in active)
                assert ok == (u == v)
                if not ok:
                    invalid += 1
                    continue
                valid += 1
                mixed = any(u) and not all(u)
                splice = tuple(pair[0] for pair in active)
                assert (splice not in image) == (g != j and mixed)
                disagreements += int(splice not in image)
        assert Msum == 60 * sizes[0] * (60 - sizes[1])
        assert Ksum <= 58 * 3600
    assert min(valid, invalid, disagreements) > 0
    print("A5 contexts:", contexts, "valid splices:", valid, "malformed:", invalid,
          "inconsistent mixed splices:", disagreements)
    check_host(mul)


def check_host(mul):
    """Solve every balanced splice of each pair on one simple regular A5 host."""
    rows = [(0, 1, 2), (0, 1, 3), (2, 0, 4), (4, 3, 5), (2, 5, 6), (3, 6, 7),
            (1, 7, 8), (8, 5, 9), (7, 9, 10), (10, 8, 4), (6, 10, 9), (9, 8, 10),
            (0, 1, 11), (2, 11, 3), (11, 4, 5), (6, 7, 11)]
    assert len({frozenset(r) for r in rows}) == 16 and all(len(set(r)) == 3 for r in rows)
    assert Counter(i for r in rows for i in r) == Counter({i: 4 for i in range(12)})
    inv = [r.index(0) for r in mul]
    assert all(mul[0][i] == mul[i][0] == i for i in range(60))

    def encode(z):
        return tuple(mul[mul[z[a]][z[b]]][z[c]] for a, b, c in rows)

    # Pin vertices 8 and 10. Process the twelve exterior rows first,
    # then the four rows at centre 11. Check a row as soon as possible.
    schedule = []
    known = {8, 10}
    for i in (9, 11, 10, 8, 7, 5, 3, 6, 1, 2, 4, 0, 12, 13, 14, 15):
        missing = set(rows[i]) - known
        assert len(missing) <= 1
        schedule.append((i, *rows[i], next(iter(missing), None)))
        known.update(missing)
    assert known == set(range(12))
    assert sorted(s[0] for s in schedule[:12]) == list(range(12))

    def solve(u, v, stop):
        z = [None] * 12
        options = [(a,) if a == b else (a, b) for a, b in zip(u, v)]
        found = set()

        def walk(j):
            if j == stop:
                found.add(tuple(z[:11] if stop == 12 else z))
                return
            i, a, b, c, missing = schedule[j]
            if missing is None:
                if mul[mul[z[a]][z[b]]][z[c]] in options[i]:
                    walk(j + 1)
                return
            if missing == a:
                left, right = 0, mul[z[b]][z[c]]
            elif missing == b:
                left, right = z[a], z[c]
            else:
                left, right = mul[z[a]][z[b]], 0
            for g in options[i]:
                z[missing] = mul[mul[inv[left]][g]][inv[right]]
                walk(j + 1)

        for first, second in product(range(60), repeat=2):
            z[8], z[10] = first, second
            walk(0)
        return found

    def balanced(t, u, v):
        assert all(c in (a, b) for a, b, c in zip(u, v, t))
        # Rows where the words agree can go to either side.
        force_u = sum(a != b for a, b in zip(t, v))
        force_v = sum(a != b for a, b in zip(t, u))
        return max(force_u, force_v) <= 10

    # Positive control. Change only the centre. Both original words
    # are balanced splices since twelve letters agree.
    x = tuple(range(12))
    y = x[:-1] + (12,)
    u, v = encode(x), encode(y)
    assert sum(a != b for a, b in zip(u, v)) == 4
    assert {x, y} <= {w for w in solve(u, v, 16) if balanced(encode(w), u, v)}

    # A two-element exterior fibre in the same fixture. Letters are
    # indexed in the lexicographic order of even permutations.
    r = (12, 1, 14, 10, 36, 12, 25, 49, 22, 53, 40)
    s = (35, 49, 6, 41, 33, 37, 51, 48, 26, 50, 30)
    word = encode(r + (0,))
    assert word[:12] == encode(s + (0,))[:12]
    assert solve(word, word, 12) == {r, s}

    rng = Random(20261215)
    unique = hits = candidates = 0
    pairs = 32
    for _ in range(pairs):
        x, y = [tuple(rng.randrange(60) for _ in range(12)) for _ in range(2)]
        u, v = encode(x), encode(y)
        for word, seed in [(u, x), (v, y)]:
            exterior = solve(word, word, 12)
            assert seed[:11] in exterior
            assert all(encode(z + (0,))[:12] == word[:12] for z in exterior)
            unique += len(exterior) == 1
        witnesses = solve(u, v, 16)
        assert x in witnesses and y in witnesses
        candidates += len(witnesses)
        hits += sum(balanced(encode(w), u, v) for w in witnesses)
    cuts = sum(comb(16, j) for j in range(6, 11))
    print("Pair/cut cases:", pairs * cuts, "compatible seeds:", candidates,
          "balanced hits:", hits, "unique exterior fibres:", unique, "of", 2 * pairs)


def check_circuits(rng):
    """Enumerate all proofs, records and bit cuts in six-bit examples."""
    n = 6
    inputs = list(product((0, 1), repeat=n))
    cuts = [frozenset(c) for size in (2, 3, 4) for c in combinations(range(n), size)]
    records = proofs = transcripts = plugs = 0
    cases = Counter()
    overlaps = 0

    # Nodes 0..5 are raw inputs and 6..11 their negations.
    # Include equality of two one-hot letters, jumps, a small output,
    # overlap at AND, and multiple occurrences of the same gate.
    circuits = [
        [("&", 0, 3), ("&", 1, 4), ("&", 2, 5), ("|", 12, 13), ("|", 15, 14)],
        [("&", 0, 1), ("&", 2, 3), ("|", 12, 13), ("&", 14, 4), ("|", 15, 5)],
        [("|", 0, 6)],
        [("&", 0, 1), ("|", 2, 3), ("&", 12, 13), ("|", 12, 4), ("&", 14, 15)],
        [("|", 0, 7), ("|", 2, 9), ("&", 12, 13), ("&", 14, 4),
         ("|", 15, 12), ("&", 16, 5)],
    ]
    for _ in range(12):
        ops = []
        last = rng.randrange(2 * n)
        for i in range(8):
            ops.append((rng.choice(["&", "|"]), last, rng.randrange(2 * n + i)))
            last = 2 * n + i
        circuits.append(ops)

    def verify_product(points, B):
        # A nonempty set is a rectangle iff both projections multiply to its size.
        lhs = {tuple(x[i] for i in B) for x in points}
        rhs = {tuple(x[i] for i in range(n) if i not in B) for x in points}
        assert len(lhs) * len(rhs) == len(points)

    for number, ops in enumerate(circuits):
        gates = [("lit", i, int(i < n)) for i in range(2 * n)] + ops
        root = len(gates) - 1
        support = [frozenset([i % n]) for i in range(2 * n)]
        for _, u, v in ops:
            support.append(support[u] | support[v])

        def evaluate(x):
            values = list(x) + [1 - b for b in x]
            for op, u, v in ops:
                values.append(values[u] & values[v] if op == "&" else values[u] | values[v])
            return values

        def traces(g, values):
            # Each node stores its actual leaf set, independently of support[g].
            if not values[g]:
                return []
            op, u, v = gates[g]
            if op == "lit":
                return [(g, support[g], ())]
            if op == "|":
                return [(g, t[1], (t,)) for child in (u, v) for t in traces(child, values)]
            return [(g, a[1] | b[1], (a, b))
                    for a in traces(u, values) for b in traces(v, values)]

        def load(t, outside=frozenset()):
            g, _, children = t
            bound = len(support[g] & outside)
            for i, sub in enumerate(children):
                extra = children[1 - i][1] if len(children) == 2 else frozenset()
                bound = max(bound, load(sub, outside | extra))
            return bound

        def choose(t):
            outside = frozenset()
            allowed = frozenset(range(n))
            key = ("root", root)
            while len(support[t[0]]) > 4:
                g, _, children = t
                if len(children) == 2:
                    left, right = children
                    if len(support[left[0]]) < len(support[right[0]]):
                        left, right = right, left
                    t = left
                    outside |= right[1]
                    assert len(support[t[0]]) >= 2
                else:
                    t = children[0]
                    allowed = support[g]
                    key = ("jump", g, t[0])
            hole = t[0]
            B = support[hole]
            if len(B) >= 2:
                key = ("gate", hole)
            else:
                B |= frozenset(sorted(allowed - B)[:2 - len(B)])
            assert B in cuts
            return key, hole, B, B & outside

        table = {x: evaluate(x) for x in inputs}
        groups = defaultdict(set)
        for x, values in table.items():
            all_proofs = traces(root, values)
            assert bool(all_proofs) == bool(values[root])
            if number == 0 and sum(x[:3]) == sum(x[3:]) == 1:
                assert bool(values[root]) == (x[:3] == x[3:])
            for t in all_proofs:
                desc, g, B, J = choose(t)
                cases[desc[0]] += 1
                assert len(J) <= load(t)
                overlaps += bool(J)
                proofs += 1
                record = tuple((i, x[i]) for i in sorted(J))
                groups[desc, g, B, record].add(x)

        for (_, g, B, record), points in groups.items():
            # Enlarge the first factor to *every* assignment satisfying the gate
            # and record, keeping the second projections of observed contexts.
            patterns = {tuple(x[i] for i in range(n) if i not in B) for x in points}
            rectangle = {x for x in inputs if table[x][g] and all(x[i] == b for i, b in record)
                         and tuple(x[i] for i in range(n) if i not in B) in patterns}
            assert points <= rectangle
            verify_product(rectangle, B)
            assert all(table[x][root] for x in rectangle)
            records += 1
            plugs += len(rectangle)

        edges = [(i, n + i) for i in range(n)]
        for i, (_, u, v) in enumerate(ops, 2 * n):
            edges.extend([(u, i), (v, i)])
        for B in cuts:
            party = [i in B for i in range(n)] + [rng.choice([True, False]) for _ in gates[n:]]
            sent = {u for u, v in edges if party[u] != party[v]}
            by_record = defaultdict(set)
            for x, values in table.items():
                if values[root]:
                    by_record[tuple(values[i] for i in sorted(sent))].add(x)
            for points in by_record.values():
                verify_product(points, B)
                transcripts += 1

    assert set(cases) == {"gate", "root", "jump"} and overlaps
    print("Proofs:", proofs, "with overlap in record:", overlaps, "records:", records,
          "plugged inputs:", plugs, "crossing records:", transcripts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the checks are enabled.")
    rng = Random(513)
    certificates()
    check_information(rng)
    check_types()
    check_stars(rng)
    check_circuits(rng)
