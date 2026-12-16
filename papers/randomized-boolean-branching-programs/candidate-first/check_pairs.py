"""Finite illustrations of the simulations and counting tests in AG--AK."""

from collections import Counter, defaultdict
from hashlib import shake_256
from itertools import combinations, permutations, product
from math import comb, log2


def masks(n, t):
    for indices in combinations(range(n), t):
        yield sum(1 << i for i in indices)


def dist(x, y):
    return (x ^ y).bit_count()


def play(n, upper, y, coins, extra, answer):
    """Choose one of several interleaved policies. Complete 1 to upper pairs."""
    seen, pairs, path = set(), set(), []
    state = 17 * y + 9 * coins + 7
    for step in range(n):
        options = []
        for pos in range(2 * n + (extra is not None)):
            if pos in seen:
                continue
            new = seen | {pos}
            done = sum({i, i + n} <= new for i in range(n))
            remaining = n - step - 1
            single = len(new - {2 * n}) - 2 * done
            if done <= upper and (done or remaining + min(single, 1) >= 2):
                options.append(pos)
        pos = options[state % len(options)]
        if pos == 2 * n:
            value = extra
        else:
            i = pos % n
            value = answer(i, pos >= n, i in pairs)
            pairs.add(i)
        seen.add(pos)
        path.append((pos, value))
        state = (state * 13 + 19 * value + 7 * pos + 3) % 103
    done = sum({i, i + n} <= seen for i in range(n))
    assert 1 <= done <= upper and len(pairs) <= n - 1
    return tuple(path)


def variation(left, right):
    assert left.total() == right.total()
    return (left - right).total()  # counts on the same denominator


def hybrids():
    n = 4
    words = range(1 << n)
    runs = comparisons = 0
    shapes = set()
    for upper, coins, extra in product((1, 2), range(6), (None, 0, 1)):
        real, middle, ideal = Counter(), Counter(), Counter()
        known_u, free_g, known_r, free_f = (Counter() for _ in range(4))
        for u, y in product(words, range(4)):
            first_words = set()
            for b in words:
                a = u ^ b
                f = ((u & 3) == 3) ^ (u >> 3)
                g = ((b & 5) == 5) ^ ((b >> 1) & 1)
                args = n, upper, y, coins, extra
                path = play(*args, lambda i, side, second: ((a if side else b) >> i) & 1)
                # Record first replies in R. Use B on untouched indices.
                first, done = {}, []
                for pos, reply in path:
                    if pos == 2 * n:
                        continue
                    i = pos % n
                    if i in first:
                        done.append(i)
                        assert first[i] ^ reply == (u >> i) & 1
                    else:
                        first[i] = reply
                r = sum(first.get(i, (b >> i) & 1) << i for i in range(n))
                first_words.add(r)
                shapes.add((len(done), len(first), 2 * n in dict(path)))
                used_v, used_u = set(), []

                def with_u(i, side, second):
                    if not second:
                        used_v.add(i)
                    assert i in used_v
                    return ((b ^ (u if side else 0)) >> i) & 1

                def with_r(i, side, second):
                    if second:
                        used_u.append(i)
                    return ((r ^ (u if second else 0)) >> i) & 1

                assert play(*args, with_u) == path == play(*args, with_r)
                assert used_v == set(first) and used_u == done
                assert len(used_v) <= n - 1 and len(used_u) <= upper
                runs += 1
                key = y, path
                ideal[key] += 1
                free_f[r, key] += 1
                if y >> 1 == f:
                    middle[key] += 2
                    known_r[r, key] += 2
                    free_g[u, key] += 2
                    if y & 1 == g:
                        real[key] += 4
                        known_u[u, key] += 4
            assert first_words == set(words)
        direct = variation(real, ideal)
        first_gap, second_gap = variation(real, middle), variation(middle, ideal)
        assert direct <= first_gap + second_gap
        assert first_gap <= variation(known_u, free_g)
        assert second_gap <= variation(known_r, free_f)
        comparisons += 1
    assert {s[0] for s in shapes} == {1, 2}
    assert {s[2] for s in shapes} == {False, True}
    print(f"Interleaved physical and simulated paths: {runs}")
    print(f"Exact variation comparisons across the three laws: {comparisons}")


def branching():
    for n in (12, 16):
        a = n // 4
        choices = list(combinations(range(a, n), n // 2))
        assert comb(n - a, n // 2) >= 1 << (2 * a)
        seen = Counter()
        for answers in range(1 << n):
            chosen = choices[answers % (1 << (2 * a))]
            positions = (1 << (2 * a)) - 1
            for j, i in enumerate(chosen):
                side = ((answers >> (2 * a + j - 1)) & 1) if j else 0
                positions |= 1 << (2 * i + side)
            assert positions.bit_count() == n
            seen[positions] += 1
        assert set(seen.values()) == {2} and len(seen) == 1 << (n - 1)
        print(f"N={n}, fixed completions: {a}, distinct final sets: {len(seen)}")


def matching(left, right):
    """Minimum charge for flipping one B bit between two slices, with k=2."""
    # Matching one more available pair costs at most the unmatched penalty.
    size = min(len(left), len(right))
    cost, pairs = min(
        (sum(dist(a, b) for a, b in zip(source, target)) + 2 * (len(left) - size),
         tuple(zip(source, target)))
        for source in combinations(left, size)
        for target in permutations(right, size)
    )
    return cost, dict(pairs)


def fibres():
    # A fibre in four bits is specified by four subsets of the A square.
    # This includes every possible 2+2 split up to permutation.
    rows = [tuple(a for a in range(4) if j >> a & 1) for j in range(16)]
    tab = {(l, r): matching(rows[l], rows[r]) for l, r in product(range(16), repeat=2)}
    projections = {(j, s): {a & s for a in rows[j]}
                   for j in range(16) for s in (1, 2, 3)}
    cases = chains = path_count = 0
    for slices in product(range(16), repeat=4):
        fibre = [(b, a) for b in range(4) for a in rows[slices[b]]]
        if not fibre:
            continue
        cases += 1
        table = {i: [tab[slices[b], slices[b ^ i]] for b in range(4)] for i in (1, 2)}
        # For a uniform B' the exact-match acceptance numerator under the
        # ideal law counts the distinct S projections, even for an uneven fibre.
        for s in (1, 2, 3):
            assert sum(len(projections[j, s]) for j in slices) <= len(fibre)
        for order in ((1, 2), (2, 1)):
            budget = sum(cost for i in order for cost, _ in table[i])
            charge = 0
            # The empty flip mask has zero charge and preserves every row.
            for flips in (order[:1], order[1:], order):
                survivors = set()
                for b, a in fibre:
                    start = a
                    path_cost = 0
                    path_count += 1
                    for i in flips:
                        target = table[i][b][1].get(a)
                        if target is None:
                            path_cost += 2
                            break
                        path_cost += dist(a, target)
                        a, b = target, b ^ i
                    else:
                        assert (b, a) not in survivors
                        survivors.add((b, a))
                        assert a in rows[slices[b]] and dist(a, start) <= path_cost
                        if not path_cost:
                            assert all((start & s) in projections[slices[b], s]
                                       for s in (1, 2, 3))
                    charge += path_cost
            # Each direction was flipped in exactly two masks.
            assert charge <= 2 * budget
            chains += 1
    print(f"Nonempty fibres: {cases}, ordered charge bounds: {chains}, paths: {path_count}")


def branch_tests():
    # A hidden nonlinear branch selector with two different permutations.
    n, h, lam = 5, 1, 1
    words = range(1 << n)

    def perm(z, b):
        return ((b << 1) & 31) | (b >> 4) if z else b

    def label(a, b):
        return ((a & b).bit_count() ^ (b >> 2)) & 1

    def combine(z, f, g):
        return (3 * ((f << lengths[z]) | g) + z) & 31

    checks = first = second = missed = 0
    for lengths in ((0, 5), (1, 4), (3, 2)):
        inputs = []
        for a, b in product(words, repeat=2):
            z = label(a, b)
            u = a ^ perm(z, b)
            q = lengths[z]
            y = combine(z, u >> q, b % (1 << q))
            inputs.append((a, b, u, z, y))
        for t in range(n + 1):
            for s, erased in product(masks(n, t), repeat=2):
                counts = defaultdict(Counter)
                for a, b, u, z, y in inputs:
                    counts[u, z, b & ~erased][a & s] += 1
                entropy = 0
                for (u, z, kept), hist in counts.items():
                    assert len(hist) <= 1 << (s & perm(z, erased)).bit_count()
                    entropy += sum(v * log2(hist.total() / v) for v in hist.values())
                # L=1. Build both tests from the actual conditional histograms.
                allowed = defaultdict(set)
                for z, q in enumerate(lengths):
                    if t <= q - h - lam:
                        first += 1
                        for b in words:
                            for f in range(1 << (n - q)):
                                y = combine(z, f, b % (1 << q))
                                allowed[z, b & ~erased].update(
                                    (y, a & s) for a in words)
                    elif t >= q + h + lam + 1:
                        second += 1
                        for (u, branch, kept), hist in counts.items():
                            if branch == z:
                                for x, v in hist.items():
                                    if 2 * v >= hist.total():
                                        allowed[z, kept].update(
                                            (combine(z, u >> q, g), x)
                                            for g in range(1 << q))
                for kept in {b & ~erased for b in words}:
                    left, right = (allowed[z, kept] for z in range(2))
                    assert max(len(left), len(right)) <= 1 << (n + t - h - lam)
                    assert len(left | right) <= 1 << (n + t - lam)
                rare = 0
                for a, b, u, z, y in inputs:
                    q = lengths[z]
                    hit = (y, a & s) in allowed[z, b & ~erased]
                    if t <= q - h - lam:
                        assert hit
                    if t >= q + h + lam + 1 and not hit:
                        hist = counts[u, z, b & ~erased]
                        assert 2 * hist[a & s] < hist.total()
                        rare += 1
                assert rare <= entropy + 1e-10
                missed += rare
                checks += 1
    assert first and second and missed
    print(f"Conditional laws: {checks}, first tests: {first}, second tests: {second}")
    print(f"Real rows missing the second test at their actual label: {missed}")


def polynomial_records():
    """Choose S using nonconstant parts after fixing the first answers."""
    # The visible word has two more bits in addition to the t erased bits.
    # N is the number of row indices available for the pigeonhole step.
    n, b = 128, 2
    checks = lists = 0
    selections = defaultdict(set)
    for degree, labels, width in ((1, 2, 1), (2, 2, 1), (2, 1, 2)):
        for t, y in product(range(b + 1), range(8)):
            terms = [v for v in range(16) if v.bit_count() <= degree]
            entries = list(product(range(n), range(labels), range(width)))
            # The coefficient of each monomial depends on y, row and channel.
            polys = {}
            for i, z, j in entries:
                seed = 113 * (y + 3) + 71 * (i + 1) + 193 * (1 + z + 2 * j)
                word = (seed**3 ^ (seed * 6353) ^ (seed >> 2)) >> 3
                polys[i, z, j] = [v for l, v in enumerate(terms) if (word >> l) & 1]
            for kept in range(0, 16, 1 << t):
                def values(key):
                    return tuple(sum((v & x) == v for v in polys[key]) % 2
                                 for x in range(kept, kept + (1 << t)))

                evaluation = {key: values(key) for key in entries}
                groups = defaultdict(list)
                for i in range(n):
                    # A truth table modulo the constant has exactly the same
                    # equality classes as the nonconstant coefficient record.
                    record = []
                    for z, j in product(range(labels), range(width)):
                        table = evaluation[i, z, j]
                        record.extend(bit ^ table[0] for bit in table[1:])
                    groups[tuple(record)].append(i)
                monomials = sum(comb(t, j) for j in range(1, min(degree, t) + 1))
                assert len(groups) <= 1 << (labels * width * monomials) <= n // b
                chosen = tuple(max(groups.values(), key=len)[:t])
                assert len(chosen) == t
                selections[degree, labels, t, y].add(chosen)
                checks += 1
                for z, u in product(range(labels), range(8)):
                    def response(i, w):
                        return ((w + i + y + u) * (w + 3 * z + 1) >> 1) & 1

                    zero = {i: sum(evaluation[i, z, j][0] << j for j in range(width))
                            for i in chosen}
                    allowed = {tuple(response(i, zero[i] ^ v) for i in chosen)
                               for v in range(1 << width)}
                    assert len(allowed) <= 1 << width
                    for a in range(1 << t):
                        actual = tuple(response(i, sum(evaluation[i, z, j][a] << j
                                                       for j in range(width)))
                                       for i in chosen)
                        assert actual in allowed
                    lists += 1
    assert all(len(v) == 1 for k, v in selections.items() if k[0] == 1)
    assert any(len(v) > 1 for k, v in selections.items() if k[0] == 2)
    print(f"Linear and quadratic record partitions: {checks}, conditional lists: {lists}")


def parity_masks(columns, t, a):
    """Stop at a large collision class. Return independent kernel vectors."""
    collisions = defaultdict(list)
    for indices in combinations(range(len(columns)), t // (2 * a)):
        value, mask = 0, 0
        for i in indices:
            value ^= columns[i]
            mask |= 1 << i
        group = collisions[value]
        group.append(mask)
        if len(group) > 1 << a:
            pivots, selected = {}, []
            for other in group[1:]:
                v = other ^ group[0]
                while v and v.bit_length() in pivots:
                    v ^= pivots[v.bit_length()]
                if v:
                    pivots[v.bit_length()] = v
                    selected.append(other ^ group[0])
                if len(selected) == a:
                    return selected
    raise AssertionError("no sufficiently large collision class")


def arbitrary_sums():
    # N, t, number of independent parities, labels, list size per label,
    # basis words per label (0 means to use all separate table entries).
    cases = [(256, 2, 1, 1, 2, 0), (1024, 4, 1, 1, 1, 0),
             (512, 8, 2, 1, 3, 9), (512, 8, 2, 2, 2, 5)]
    tests = real = ideal = 0
    for (n, t, a, labels, size, rank), seed in product(cases, range(16)):
        d = rank or (1 << t)
        assert 1 << (labels * (size + d) + a) < comb(n, t // (2 * a))

        def word(z, j):
            key = f"{n}/{t}/{seed}/{z}/{j}".encode()
            return int.from_bytes(shake_256(key).digest(n // 8), "little")

        groups = [[word(z, j) for j in range(size + d)] for z in range(labels)]
        rows = [row for group in groups for row in group]
        columns = [sum(((row >> i) & 1) << j for j, row in enumerate(rows))
                   for i in range(n)]
        selected = parity_masks(columns, t, a)
        support = 0
        for mask in selected:
            support |= mask
        assert support.bit_count() <= t

        def passes(x):
            return all((mask & x).bit_count() % 2 == 0 for mask in selected)

        assert all(passes(x) for x in rows)
        # Test all possible completions of the missing B bits at both labels.
        for group in groups:
            possible, generators = group[:size], group[size:]
            for bits in range(1 << t):
                if not rank:
                    p = generators[bits]
                else:
                    p = generators[0]
                    for j, row in enumerate(generators[1:]):
                        if (bits >> j) & 1:
                            p ^= row
                for u in possible:
                    assert passes(u ^ p)
                    real += 1
        # The ideal acceptance fraction is exactly 2^(-a) on the queried bits.
        places = [i for i in range(n) if (support >> i) & 1]
        hits = 0
        for assignment in range(1 << len(places)):
            x = sum(((assignment >> j) & 1) << i for j, i in enumerate(places))
            hits += passes(x)
            ideal += 1
        assert hits << a == 1 << len(places)
        tests += 1
    print(f"Parity systems: {tests}, real sums: {real}, ideal answers: {ideal}")


if __name__ == "__main__":
    hybrids()
    branching()
    fibres()
    branch_tests()
    polynomial_records()
    arbitrary_sums()
