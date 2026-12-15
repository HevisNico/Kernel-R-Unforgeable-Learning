#!/usr/bin/env python3
"""Finite checks for short accepting proofs. Python 3.10+, no dependencies."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random


def check_constants():
    # Linear lower bound (6) on the three vertices of the feasible triangle.
    cap = F(112, 1000)
    assert F(1, 9) + F(1, 2000) < cap
    margins = [
        F(7, 8) - F(7, 4) * x - F(7, 2) * y - F(7, 18) * F(201, 200) * (1 + x - y)
        for x, y in [(0, 0), (cap, 0), (0, 2 * cap / 3)]
    ]
    assert min(margins) == margins[1] > F(244, 1000)
    assert F(243, 1000) - F(1, 4000) > F(24, 100) > F(14, 59)
    # tau=10^-4 works in (8). h(t) <= t log(e/t) and e * 59 * 10^4 < 2^21.
    # log 2 < 1 and log(1+x) >= x/(1+x).
    assert 3 * 59 * 10**4 < 2**21
    assert F(21, 10000) < F(1, 2) * (1 - F(1400, 1416))
    print("Minimum before the dirty-centre loss:", min(margins))


def incidences(prefix=(), used=0):
    """Restricted growth order, with unordered indices within each pair."""
    if len(prefix) == 4:
        yield prefix
        return
    for i in range(used + 1):
        m = max(used, i + 1)
        yield from incidences(prefix + ((i,),), m)
        for j in range(i + 1, m + 1):
            yield from incidences(prefix + ((i, j),), max(m, j + 1))


def check_colours():
    stars = assignments = 0
    for rows in incidences():
        union = set().union(*rows)
        assert union == set(range(len(union)))
        # Count components by merging intersecting sets.
        parts = []
        for row in rows:
            merged = set(row)
            for part in parts.copy():
                if part & merged:
                    merged.update(part)
                    parts.remove(part)
            parts.append(merged)
        l = len(union)
        r = sum(map(len, rows)) - 4
        b = 4 + r - l
        a = len(parts)
        assert a >= 4 - b
        direct = 0
        for colours in product(range(2), repeat=l):
            assignments += 1
            if len(set(colours)) == 2 and all(
                colours[row[0]] == colours[row[-1]] for row in rows
            ):
                direct += 1
        assert direct == 2**a - 2
        bound = F(1, 2**r) * max(0, 1 - F(2**b, 8))
        assert F(direct, 2**l) >= bound >= F(7, 8) - F(7, 16) * r - F(7, 24) * b
        stars += 1
    print("Star incidence lists:", stars, "colourings:", assignments)


def products_a5():
    perms = [
        p for p in permutations(range(5))
        if sum(p[i] > p[j] for i, j in combinations(range(5), 2)) % 2 == 0
    ]
    assert len(perms) == 60
    index = {p: i for i, p in enumerate(perms)}
    return [[index[tuple(p[i] for i in r)] for r in perms] for p in perms]


def check_splices(rng):
    # Two disjoint stars with fixed exterior. Each centre occurs in all
    # three possible positions. Two red and two blue predicates are DNFs
    # assembled from the true terms supplied by the different planted words.
    mul = products_a5()
    maps = []
    for pos in (0, 1, 2, 1, 2, 0, 1, 2):
        a, b = rng.randrange(60), rng.randrange(60)
        rows = []
        for g in range(60):
            triple = [a, b]
            triple.insert(pos, g)
            i, j, k = triple
            rows.append(mul[mul[i][j]][k])
        assert len(set(rows)) == 60
        maps.append(rows)

    def inconsistent(word):
        return sum(
            len({maps[e].index(word[e]) for e in range(start, start + 4)}) > 1
            for start in range(0, len(word), 4)
        )

    def encode(seed):
        return tuple(row[seed[e // 4]] for e, row in enumerate(maps))

    groups = defaultdict(list)
    terms = [set() for _ in range(4)]
    for seed in product(range(60), repeat=2):
        word = encode(seed)
        pattern = tuple(1 + g % 14 for g in seed)
        colours = tuple((pattern[e // 4] >> (e % 4)) & 1 for e in range(8))
        assert not inconsistent(word)
        certs = [[] for _ in terms]
        for colour in range(2):
            rows = [e for e, c in enumerate(colours) if c == colour]
            rng.shuffle(rows)
            for i, e in enumerate(rows):
                certs[2 * colour + i % 2].append((e, word[e]))
                if rng.randrange(3) == 0:
                    certs[2 * colour + (i + 1) % 2].append((e, word[e]))
        assert all(certs)
        certs = tuple(tuple(sorted(c)) for c in certs)
        for dnf, cert in zip(terms, certs):
            dnf.add(cert)
        groups[colours].append((seed, word, certs))

    pairs = changed = 0
    assert len(groups) == 14**2
    for colours, group in groups.items():
        for (u, a, ca), (v, b, cb) in product(group, repeat=2):
            mixed = tuple((a if red else b)[e] for e, red in enumerate(colours))
            for dnf, term in zip(terms, cb[:2] + ca[2:]):
                assert term in dnf and all(mixed[e] == letter for e, letter in term)
            d = sum(x != y for x, y in zip(u, v))
            assert inconsistent(mixed) == d
            pairs += 1
            changed += d > 0 and any(
                tuple(e for e, _ in left) != tuple(e for e, _ in right)
                for left, right in zip(ca, cb)
            )
    assert changed
    print("Matching-pattern pairs:", pairs, "with changed centres and supports:", changed)

    # Model the two sources of inconsistent stars in (3). A changed exterior
    # neighbour alters a single row in these disjoint stars. Allow collisions
    # and cancellations with the corrupted letters.
    base = encode((2, 3)) + encode((4, 5))
    maps.extend(maps.copy())
    trials = 0
    for star_errors in range(3):
        for exterior in range(5):
            for _ in range(50):
                word = list(base)
                for _ in range(exterior + star_errors):
                    i = rng.randrange(len(word))
                    word[i] = mul[word[i]][rng.randrange(1, 60)]
                assert inconsistent(word) <= exterior + star_errors
                trials += 1
    print("Exterior and row perturbations:", trials)


def check_fragments():
    """Enumerate proofs in an AND/OR DAG and plug pieces across different proofs."""
    # 0 is true, the next six gates are literals in complementary pairs.
    gates = [("one",)] + [("lit", i // 2, i % 2) for i in range(6)]
    gates.extend([
        ("or", 1, 3), ("or", 2, 5), ("and", 7, 8), ("and", 7, 6),
        ("or", 9, 10), ("and", 11, 0), ("and", 11, 12), ("or", 13, 9),
        ("and", 14, 11),
    ])
    root = len(gates) - 1
    inputs = list(product(range(2), repeat=3))
    universe = (1 << len(inputs)) - 1
    tables = []
    proofs = []
    for g, gate in enumerate(gates):
        op = gate[0]
        if op in ("one", "lit"):
            p = [(g, ())]
            t = sum(1 << i for i, x in enumerate(inputs) if op == "one" or x[gate[1]] == gate[2])
        elif op == "and":
            _, a, b = gate
            p = [(g, pair) for pair in product(proofs[a], proofs[b])]
            t = tables[a] & tables[b]
        else:
            _, a, b = gate
            p = [(g, (child,)) for child in proofs[a] + proofs[b]]
            t = tables[a] | tables[b]
        proofs.append(p)
        tables.append(t)
    valid = set(proofs[root])
    assert 0 < tables[root] < universe

    def stats(tree):
        g, children = tree
        if children is None:  # hole
            return 0, universe
        if not children:
            return int(gates[g][0] == "lit"), tables[g]
        weight, mask = 0, universe
        for child in children:
            w, ok = stats(child)
            weight += w
            mask &= ok
        return weight, mask

    def cut(tree, limit):
        g, children = tree
        holes, residual = [], []
        for child in children:
            piece, pending = cut(child, limit)
            if stats(piece)[0] >= limit:
                holes.append((piece, pending))
                residual.append((piece[0], None))
            else:
                holes.extend(pending)
                residual.append(piece)
        return (g, tuple(residual)), holes

    def describe(parts):
        piece, rest = parts
        desc, pieces = [], [piece]
        for child in rest:
            d, p = describe(child)
            desc.append(d)
            pieces.extend(p)
        return (piece[0], tuple(desc)), pieces

    def restore(desc, pieces):
        g, children = desc
        piece = next(pieces)
        assert piece[0] == g
        replacements = iter(restore(child, pieces) for child in children)

        def fill(t):
            i, kids = t
            if kids is None:
                repl = next(replacements)
                assert repl[0] == i
                return repl
            return i, tuple(fill(child) for child in kids)

        result = fill(piece)
        assert next(replacements, None) is None
        return result

    counts = Counter()
    for limit in range(1, 6):
        groups = {}
        original = defaultdict(set)
        for proof in valid:
            weight, mask = stats(proof)
            if not mask:
                continue
            desc, parts = describe(cut(proof, limit))
            assert 1 <= len(parts) <= 1 + weight // limit
            assert sum(stats(p)[0] for p in parts) == weight
            assert all(stats(p)[0] <= 2 * limit for p in parts)
            assert all(stats(p)[0] >= limit for p in parts[1:])
            assert restore(desc, iter(parts)) == proof
            original[desc].add(tuple(parts))
            for pool, part in zip(groups.setdefault(desc, [set() for _ in parts]), parts):
                pool.add(part)
            counts["proofs"] += 1
        covered = 0
        for desc, pools in groups.items():
            counts["records"] += 1
            for selection in product(*pools):
                pieces = iter(selection)
                combined = restore(desc, pieces)
                assert next(pieces, None) is None and combined in valid
                passing = universe
                for piece in selection:
                    passing &= stats(piece)[1]
                assert stats(combined)[1] == passing
                assert not passing & ~tables[root]
                covered |= passing
                counts["combinations"] += 1
                if selection not in original[desc]:
                    counts["new combinations"] += 1
        assert covered == tables[root]
    assert counts["new combinations"] > 0
    print("Proof reconstruction:", dict(counts))


if __name__ == "__main__":
    check_constants()
    check_colours()
    check_splices(Random(501215))
    check_fragments()
