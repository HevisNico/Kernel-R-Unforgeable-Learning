#!/usr/bin/env python3
"""Finite checks for A5_joint_thresholds.md. Python 3.10+, standard library.

Integer and rational checks are exact. DFT and trigonometric checks use
floating point and explicit tolerances. No asymptotic host claim is tested.
"""
from cmath import exp
from collections import Counter
from fractions import Fraction
from itertools import product
from math import log, pi, prod, sin, sqrt
from random import Random


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def power_sums(points, t):
    """Ordered t-fold sums with exact multiplicities."""
    zero = (0,) * len(points[0])
    counts = Counter({zero: 1})
    for _ in range(t):
        result = Counter()
        for x, multiplicity in counts.items():
            for y in points:
                result[add(x, y)] += multiplicity
        counts = result
    assert sum(counts.values()) == len(points) ** t
    return counts


def test_prefix_orthogonality():
    # The first variation is zero when the two blocks are far enough apart.
    # With adjacent blocks it need not be zero. At t=2, 3+3=2+4.
    def overlap(low, high, t):
        lhs = power_sums(low, t)
        rhs = power_sums(low, t - 1)
        return sum(lhs[add(y, z)] * count for y, count in rhs.items() for z in high)

    assert overlap([(2,), (3,)], [(4,)], 2) > 0
    for t in range(1, 13):
        gap = 1 + (2 * t - 1).bit_length()
        endpoint = 1 << (3 + gap)
        low = [(8,), (11,), (15,)]
        high = [(endpoint,), (endpoint + 1,)]
        assert overlap(low, high, t) == 0
    return 12


def score(row, x):
    return row[0] + dot(row[1:], x)


def oriented(row, answer):
    """Integer score >= 0, including ties, becomes an oriented strict test."""
    direction = 1 if answer else -1
    return (direction * (2 * row[0] + 1),) + tuple(2 * direction * a for a in row[1:])


def box(point):
    assert min(point) > 0
    return tuple(z.bit_length() - 1 for z in point)


def tent(z, j):
    d = 1 << j
    return Fraction(max(0, min(2 * z - d, 2 * d - z)), d)


def active_scales(point):
    if min(point) <= 0:
        return set()
    return set(product(*[(j, j + 1) for j in box(point)]))


def test_boxes_and_energy():
    rng = Random(501209)
    systems = 0
    energies = 0
    max_boxes = 0
    for n in range(3, 8):
        domain = list(product((0, 1), repeat=n))
        for k in (1, 2, 3):
            for repetition in range(6):
                rows = []
                for i in range(k):
                    # Include ties, opposite signs and wide gaps between integers.
                    weights = [rng.choice((-1, 0, 1)) << rng.choice((0, 3, 12, 151))
                               for _ in range(n)]
                    tie = -dot(weights, rng.choice(domain))
                    rows.append((tie, *weights))
                y = [tuple(score(row, x) for row in rows) for x in domain]
                assert all(any(v[i] == 0 for v in y) for i in range(k))
                answers = tuple(bool((repetition >> i) & 1) for i in range(k))
                tests = [oriented(row, a) for row, a in zip(rows, answers)]
                points = [tuple(score(row, x) for row in tests) for x in domain]
                reps = {}
                scales = set()
                for z, orig in zip(points, y):
                    yes = all((v >= 0) == a for v, a in zip(orig, answers))
                    assert yes == (min(z) > 0)
                    if yes:
                        reps[box(z)] = z
                        scales.update(active_scales(z))
                m = len(reps)
                assert len(scales) <= 2**k * m
                max_boxes = max(max_boxes, m)
                # A term selected by another point may only contribute if
                # all its indices are among this point's two adjacent scales.
                for z in points:
                    js = active_scales(z) & scales
                    total = sum(prod(tent(a, j) for a, j in zip(z, idx)) for idx in js)
                    assert total == int(min(z) > 0)
                systems += 1
                if not reps:
                    continue
                for t in (1, 2, 3):
                    counts = power_sums(list(reps.values()), t)
                    size = len(counts)
                    energy = sum(v * v for v in counts.values())
                    p = 2 * t
                    gap = 1 + (p - 1).bit_length()
                    assert size <= (t + 1)**n
                    assert m**(2 * t) <= size * energy
                    assert energy <= (p * p * gap)**(k * t) * m**t
                    assert m**t <= (p * p * gap)**(k * t) * size
                    energies += 1
    assert max_boxes >= 4
    return systems, energies, max_boxes


def dft_tent(j, modulus):
    d = 1 << j
    assert modulus % 2 == 1 and modulus > 8 * d
    linear = [(x, float(tent(x, j))) for x in range(1, 2 * d + 1)]
    roots = [exp(2j * pi * s / modulus) for s in range(modulus)]
    coeff = [sum(v * roots[(-r * x) % modulus] for x, v in linear) / modulus
             for r in range(modulus)]
    for r, value in enumerate(coeff):
        assert abs(value) <= 2 * d / modulus + 1e-12
        assert abs(1 - roots[r])**2 * abs(value) <= 6 / (d * modulus) + 1e-12
    assert sum(map(abs, coeff)) <= 7
    return roots, coeff


def evaluate_phase(roots, coeff, row, x):
    # Evaluate the affine phase as the product of its one-bit phases.
    modulus = len(roots)
    offset = row[0]
    return sum(
        c * roots[(r * offset) % modulus]
        * prod(roots[(r * w * v) % modulus] for w, v in zip(row[1:], x))
        for r, c in enumerate(coeff)
    )


def test_dft_and_tree():
    seams = 0
    for j in range(7):
        modulus = 8 * (1 << j) + 5
        roots, coeff = dft_tent(j, modulus)
        for z in range(-(modulus // 2), modulus // 2 + 1):
            value = evaluate_phase(roots, coeff, (z,), ())
            assert abs(value - float(tent(z, j))) < 1e-10
            seams += 1

    # An adaptive depth-two tree. The root and child comparisons allow ties.
    rows = [(0, 1, -1, 1, 0, -1), (-1, 1, 1, 0, 1, -1), (0, 0, 1, -1, 1, 0)]
    domain = list(product((0, 1), repeat=5))
    tables = {}
    seen = set()
    queried = 0
    for a, b in product((False, True), repeat=2):
        tests = [oriented(rows[0], a), oriented(rows[1 + int(a)], b)]
        values = [tuple(score(row, x) for row in tests) for x in domain]
        scales = set().union(*(active_scales(v) for v in values))
        for x, z in zip(domain, values):
            expected = (score(rows[0], x) >= 0) == a and (score(rows[1 + int(a)], x) >= 0) == b
            assert expected == (min(z) > 0)
            if expected:
                assert x not in seen
                seen.add(x)
            predicted = 0j
            for idx in scales:
                term = 1 + 0j
                for row, j in zip(tests, idx):
                    key = (row, j)
                    if key not in tables:
                        bound = max(1 << j, max(abs(score(row, u)) for u in domain))
                        roots, coeff = dft_tent(j, 8 * bound + 1)
                        tables[key] = {u: evaluate_phase(roots, coeff, row, u) for u in domain}
                    term *= tables[key][x]
                predicted += term
            assert abs(predicted - int(expected)) < 1e-9
            queried += 1
    assert len(seen) == len(domain)
    return seams, queried


def test_triangular_matrix():
    # Test (T^{-1})^T T^{-1} on the proposed sine vectors.
    total = 0
    for d in range(1, 9):
        size = 1 << d
        nuclear = 0.0
        for j in range(1, size + 1):
            angle = (2 * j - 1) * pi / (2 * size + 1)
            singular = 1 / (2 * sin(angle / 2))
            nuclear += singular
            vec = [sin(i * angle) for i in range(size + 1)]
            vec.append(vec[-1])
            for i in range(1, size + 1):
                value = 2 * vec[i] - vec[i - 1] - vec[i + 1]
                assert abs(value - vec[i] / singular**2) < 1e-10
            total += 1
        assert nuclear / size >= log(size) / pi
        assert nuclear / size >= sqrt(5) / 2 - 1e-12
    return total


def test_local_bases():
    """Exercise Lemma 5 with gate-dependent tables on a 3-letter alphabet.

    For modulus 2 the table expansions and reconstruction are exact integers.
    For moduli 3, 4 and 5 we check complex identities numerically. The Fourier
    transform of the last three coordinates uses floating point in all cases.
    """
    prefixes = list(product(range(3), repeat=3))
    suffixes = prefixes
    rng = Random(501209)
    reconstructions = 0
    nonempty = 0
    far_pairs = 0
    for p in (2, 3, 4, 5):
        z = -1 if p == 2 else exp(2j * pi / p)
        alphabet = [(1, z**i, z**j) for i, j in product(range(p), repeat=2)]
        one, two = (1, 1, 1), (1, z, 1)
        basis = [one, two, (0, 0, 1)]
        dual = sqrt(6) * max(1, 1 / abs(z - 1))

        def coordinates(table):
            x, y = table[1:]
            b = int(x == -1) if p == 2 else (x - 1) / (z - 1)
            return (1 - b, b, y - 1)

        def evaluate(tables, point):
            return prod(t[j] for t, j in zip(tables, point, strict=True))

        for table in alphabet:
            parts = coordinates(table)
            for i in range(3):
                assert abs(sum(c * b[i] for c, b in zip(parts, basis)) - table[i]) < 1e-10
        terms = []
        for left, right in product((one, two), repeat=2):
            fixed = (rng.choice(alphabet), rng.choice(alphabet))
            for _ in range(5):
                row = (left, right, rng.choice(alphabet), rng.choice(alphabet), *fixed)
                terms.append((rng.choice((-7, -3, 1, 2, 5)), row))
            if p == 2:
                # A nontrivial exact linear dependence on four distinct tables.
                for amount, table in zip((1, -1, -1, 1), alphabet):
                    terms.append((amount * 2**250, (left, right, table, one, *fixed)))

        def distance(u, v):
            return sum(a != b for a, b in zip(u, v, strict=True))

        for i, (_, u) in enumerate(terms):
            for _, v in terms[:i]:
                if distance(u, v) > 2:
                    far_pairs += 1
                    assert any(u[l] in basis and v[l] in basis and u[l] != v[l]
                               for l in range(3))

        classes = {}
        for alpha in prefixes:
            contributing = []
            for weight, row in terms:
                factor = prod(coordinates(table)[j] for table, j in zip(row[:3], alpha))
                if abs(factor) > 1e-10:
                    contributing.append((weight * factor, row))
            if not contributing:
                continue
            assert all(distance(u, v) <= 2 for _, u in contributing for _, v in contributing)
            nonempty += 1
            base = contributing[0][1][3:]
            values = {y: sum(w * evaluate(t[3:], y) for w, t in contributing) for y in suffixes}
            reduced = {y: val * evaluate(base, y).conjugate() for y, val in values.items()}
            freq_union = set()
            for _, t in contributing:
                for r in suffixes:
                    if all(j == 0 or a != b for a, b, j in zip(t[3:], base, r)):
                        freq_union.add(r)
            assert len(freq_union) <= len(contributing) * 3**2
            fourier = {r: sum(v * exp(-2j * pi * dot(r, y) / 3)
                              for y, v in reduced.items()) / 27 for r in suffixes}
            assert all(abs(v) < 1e-8 for r, v in fourier.items() if r not in freq_union)
            sq = sum(abs(v)**2 for v in values.values()) / 27
            assert abs(sum(abs(v)**2 for v in fourier.values()) - sq) < 1e-7
            assert sum(map(abs, fourier.values())) <= sqrt(len(freq_union) * sq) + 1e-8
            classes[alpha] = (values, sq)

        squares = []
        for x, y in product(prefixes, suffixes):
            original = sum(w * evaluate(t, x + y) for w, t in terms)
            recovered = sum(evaluate(tuple(basis[j] for j in idx), x) * vals[y]
                            for idx, (vals, _) in classes.items())
            if p == 2:
                assert isinstance(original, int) and original == recovered
                assert abs(original) <= 140
            else:
                assert abs(original - recovered) < 1e-8
            reconstructions += 1
            squares.append(abs(original)**2)
        norm_squared = sum(squares) / len(squares)
        assert norm_squared > 0
        assert all(sq <= dual**6 * norm_squared + 1e-7 for _, sq in classes.values())
        if p == 2:
            fourth = sum(v**2 for v in squares) / len(squares)
            assert fourth <= len(terms)**8 * norm_squared**2
    assert far_pairs > 0
    return far_pairs, nonempty, reconstructions


def test_overlaps():
    """Branching argument of Lemma 7 on overlapping binary supports.

    A term is a multilinear polynomial modulo two, encoded by a frozenset
    of bit masks. It represents the sign (-1)**P. All arithmetic is exact.
    """
    rng = Random(501209)
    counts = Counter()

    def assignments(mask):
        v = mask
        while True:
            yield v
            if v == 0:
                return
            v = (v - 1) & mask

    def sign(poly, word):
        return (-1)**sum((word & monomial) == monomial for monomial in poly)

    def pin(poly, mask, value):
        out = set()
        for u in poly:
            if not u & mask & ~value:
                out.symmetric_difference_update([u & ~mask])
        return frozenset(out)

    def union_of(masks):
        out = 0
        for u in masks:
            out |= u
        return out

    def far_pairs(terms):
        return {(i, j) for i, (_, u) in terms.items() for j, (_, v) in terms.items()
                if i < j and union_of(u ^ v).bit_count() > 2}

    def score_table(terms, mask):
        return {x: sum(weight * sign(u, x) for weight, u in terms.values())
                for x in assignments(mask)}

    def expand(terms, mask, depth=0):
        counts["depth"] = max(depth, counts["depth"])
        far = far_pairs(terms)
        original = score_table(terms, mask)
        if not far:
            counts["leaves"] += 1
            if terms:
                centre = next(iter(terms.values()))[1]
                for _, u in terms.values():
                    assert union_of(centre ^ u).bit_count() <= 2
            return original
        counts["internal"] += 1
        useful = {}
        for i, j in sorted(far):
            diff = terms[i][1] ^ terms[j][1]
            blocks = [b for b in sorted(diff) if b and not any(b != c and b & c == b
                                                                for c in diff)]
            assert union_of(blocks) == union_of(diff)
            for block in blocks:
                useful.setdefault(block, []).append((i, j))
        block = max(useful, key=lambda a: (len(useful[a]), a.bit_count()))
        counts["nonunary"] += int(block.bit_count() > 1)
        boundary = union_of(w for _, u in terms.values() for w in u if w & block) & ~block
        counts["boundary"] += int(boundary != 0)
        rest = mask & ~(boundary | block)
        words = sorted(assignments(block))
        rebuilt = {}
        for c in assignments(boundary):
            pieces = {}
            for i, (weight, u) in terms.items():
                cut = pin(u, boundary, c)
                local = frozenset(w for w in cut if w & block)
                assert not union_of(local) & ~block
                other = cut - local
                table = tuple(sign(local, x) for x in words)
                pieces[i] = (weight, table, other)
                for x in assignments(mask & ~boundary):
                    assert sign(u, x | c) == sign(local, x) * sign(other, x)
            classes = {}
            for i, j in useful[block]:
                pair = tuple(sorted((pieces[i][1], pieces[j][1])))
                assert pair[0] != pair[1]
                classes.setdefault(pair, []).append((i, j))
            first, second = max(classes, key=lambda pair: len(classes[pair]))
            cut_pairs = set(classes[(first, second)])
            pivot = next(a for a, b in enumerate(first) if b != second[a])
            extra = [a for a in range(len(words)) if a not in (0, pivot)]
            basis = [first, second] + [tuple(int(i == a) for i in range(len(words)))
                                        for a in extra]
            children = [{} for _ in basis]
            for i, (weight, table, residual) in pieces.items():
                assert table[0] == 1
                a = (1 + first[pivot] * table[pivot]) // 2
                b = 1 - a
                coeff = [a, b] + [table[l] - a * first[l] - b * second[l] for l in extra]
                assert all(sum(val * v[l] for val, v in zip(coeff, basis)) == table[l]
                           for l in range(len(words)))
                for val, child in zip(coeff, children):
                    if val:
                        child[i] = (weight * val, residual)
            tables = []
            for child in children:
                new_far = far_pairs(child)
                assert new_far <= far - cut_pairs
                assert len(new_far) < len(far)
                counts["children"] += 1
                tables.append(expand(child, rest, depth + 1))
            for ix, x in enumerate(words):
                for y in assignments(rest):
                    rebuilt[c | x | y] = sum(v[ix] * table[y] for v, table in zip(basis, tables))
        assert rebuilt == original
        counts["values"] += len(rebuilt)
        return rebuilt

    for d in (2, 3):
        n = 8
        mask = (1 << n) - 1
        slots = [1 << i for i in range(n)]
        groups = [sum(slots[i:i + d]) for i in range(n - d + 1)]
        supports = slots + groups
        for trial in range(3):
            terms = {}
            for i in range(10):
                active = frozenset(u for u in supports if rng.randrange(2))
                weight = rng.choice((-9, -5, 1, 4, 7))
                terms[i] = (weight, active)
            if trial == 0:
                terms[10] = (2**200, terms[0][1])
                terms[11] = (-2**200, terms[0][1])
            expand(terms, mask)
    assert counts["depth"] >= 2 and counts["nonunary"] and counts["boundary"]
    return counts["children"], counts["values"], counts["depth"]


def test_one_restriction():
    """Find simultaneous witnesses and check the restricted expansion.

    Exhaustive binary examples only. Asymptotic existence uses the estimate
    in the note, not these examples.
    """
    from itertools import combinations

    n = 12
    all_bits = (1 << n) - 1
    bits = [1 << i for i in range(n)]

    def union(sets):
        acc = 0
        for item in sets:
            acc |= item
        return acc

    def sign(poly, word):
        return (-1)**sum((word & monomial) == monomial for monomial in poly)

    def witness(poly, word):
        return sum(i for i in bits if sign(poly, word & ~i) != sign(poly, word | i))

    def subs(mask):
        j = mask
        while j:
            yield j
            j = (j - 1) & mask
        yield 0

    trials = checks = pins = 0
    for d in (2, 3):
        blocks = [sum(bits[(a + j) % n] for j in range(d)) for a in range(0, n, 2)]
        base = set(bits[i] | bits[i + 1] for i in range(n - 1))
        terms = []
        for label in range(4):
            support = set(base)
            for index, block in enumerate(blocks):
                if label & (1 << (index % 2)):
                    support.symmetric_difference_update([block])
            for tweak in (set(), {bits[0]}):
                terms.append(frozenset(support | tweak))
        links = {i: union(e for row in terms for e in row if e & i) & ~i for i in bits}
        far = {(i, j): terms[i] ^ terms[j] for i, j in combinations(range(len(terms)), 2)
               if union(terms[i] ^ terms[j]).bit_count() > 2}
        by_ratio = {}
        for diff in set(far.values()):
            table = [witness(diff, y) for y in range(1 << n)]
            by_ratio[diff] = table
            for i in bits:
                if i & union(diff):
                    assert sum(bool(v & i) for v in table) * 2**(d - 1) >= 1 << n
        best = max(range(1 << n), key=lambda y: min(t[y].bit_count() for t in by_ratio.values()))
        assert all(t[best] for t in by_ratio.values())
        unresolved = set(far)
        chosen = boundary = 0
        while unresolved:
            eligible = [i for i in bits if not (boundary | chosen) & i]
            hits = {i: {a for a in unresolved if by_ratio[far[a]][best] & i} for i in eligible}
            pick = max(eligible, key=lambda i: len(hits[i]))
            assert hits[pick]
            chosen |= pick
            boundary |= links[pick]
            unresolved -= hits[pick]
        assert not chosen & boundary
        assert chosen.bit_count() >= 2
        fixed = best & boundary
        pins += boundary.bit_count()
        free = all_bits & ~(boundary | chosen)
        sig = [witness(poly, best) & chosen for poly in terms]
        assert all(sig[i] != sig[j] for i, j in far)
        weights = [3, -8, 41, -25, -5, 6, 8, 7]
        for x in subs(free):
            for y in subs(chosen):
                original = sum(a * sign(t, fixed | x | y) for a, t in zip(weights, terms))
                rec = sum(a * sign(t, fixed | x) * (-1)**((r & y).bit_count())
                          for a, t, r in zip(weights, terms, sig))
                assert original == rec
                checks += 1
        trials += 1
    return trials, pins, checks


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    print("Separated prefix tests and one adjacent-block control =", test_prefix_orthogonality())
    print("Threshold systems, energy tests, maximum box count =", test_boxes_and_energy())
    print("DFT seam positions and adaptive leaf values =", test_dft_and_tree())
    print("Sine eigenvectors checked =", test_triangular_matrix())
    print("Separated pairs, classes, score evaluations =", test_local_bases())
    print("Recursion children, score checks, maximum depth =", test_overlaps())
    print("Witness examples, pins, score checks =", test_one_restriction())
    print("All checks passed.")
