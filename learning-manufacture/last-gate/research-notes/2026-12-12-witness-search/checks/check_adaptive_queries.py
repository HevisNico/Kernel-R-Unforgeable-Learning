"""Independent finite tests for adaptive batch queries. Python 3.10+."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


def subsets(items):
    items = sorted(items)
    for size in range(len(items) + 1):
        for chosen in combinations(items, size):
            yield frozenset(chosen)


def check_repairs():
    # Nine slots per row. Rows 3 and 4 each lose three distinct blocks
    # after merging rows 0 and 1, so some selections require repair.
    rows = [set(range(9*i, 9*i+9)) for i in range(3)]
    rows.extend([{0, 1, 2, 3, *range(27, 32)}, {9, 10, 11, 12, *range(32, 37)},
                 {18, 19, 20, *range(37, 43)}, {27, 28, 32, 33, *range(43, 48)},
                 {37, 38, 43, *range(48, 54)}])
    names = frozenset(range(len(rows)))
    cells = {s: frozenset().union(*(rows[i] for i in s)) for s in subsets(names)}
    assert all(len(row) == 9 for row in rows)
    # Multiply 6.005 by 200 to perform comparisons exactly.
    def score(s, count):
        return 1201*len(s) - 200*count

    assert all(score(s, len(cells[s])) < 0 for s in cells if s)

    def greedy(s):
        accepted = set()
        touched = set()
        for i in sorted(s):
            if rows[i].isdisjoint(touched):
                accepted.add(i)
                touched.update(rows[i])
        return frozenset(accepted)

    def merged_count(s, accepted):
        return len(cells[s] - cells[accepted]) + sum(
            bool(rows[i] & cells[s]) for i in accepted)

    omissions = repairs = restored = 0
    for s in cells:
        # First selection. Absorb the maximizer and check (6).
        z = max(cells, key=lambda j: (score(j, len(cells[j] - cells[s])), len(j)))
        assert s <= z
        for j in subsets(names - z):
            assert not j or score(j, len(cells[j] - cells[z])) < 0

        # Second selection. Here all original cells start free.
        initial = greedy(s)
        assert len(s - initial) <= 9*len(s) - len(cells[s])
        outside = list(subsets(names - initial))
        for j in outside:
            assert greedy(s - j) == initial
            omissions += 1
        worst = max(outside, key=lambda j: (score(j, merged_count(j, initial)), len(j)))
        keep = frozenset(i for i in initial if not (rows[i] & cells[worst]))
        assert len(initial - keep) <= 9*len(worst)
        repairs += keep != initial
        for j in subsets(names - keep):
            assert not j or score(j, merged_count(j, keep)) < 0
            restored += 1
    assert repairs > 0
    print("Omission tests", omissions, "nontrivial repairs", repairs, "restored tests", restored)


def check_transcripts():
    # A C3 model. Five independent permutation cells supply four products.
    # The first batch determines which of the last two rows is queried.
    states = list(permutations(range(3)))
    reference = None
    samples = 0
    for pin in range(3):
        transcripts = Counter()
        full = Counter()
        for a, b, c, d, e in product(states, repeat=5):
            x = (pin + a[0] + b[0]) % 3
            y = (b[1] + c[0]) % 3
            z = (c[1] + d[0]) % 3
            w = (d[1] + e[0]) % 3
            transcripts[x, y, z if x == y else w] += 1
            full[x, y, z, w] += 1
            samples += 1
        assert len(full) == 81 and set(full.values()) == {96}
        assert len(transcripts) == 27 and set(transcripts.values()) == {288}
        if reference is not None:
            assert transcripts == reference
        reference = transcripts
    print("Adaptive paths", len(reference), "cell assignments", samples)


def check_corners():
    # In each of two blocks condition on a product x_0 + y_0 = c in C3.
    # Prescribe only x. Sample the other permutation once per setting,
    # sharing it over all corners using that setting.
    states = list(permutations(range(3)))
    pairs = list(combinations(states, 2))
    fibers = [{a: [b for b in states if (a[0]+b[0]) % 3 == c] for a in states}
              for c in range(3)]
    for fiber in fibers:
        assert all(len(fiber[a]) == 2 for a in states)
        assert all({x[t][j] for a in states for x in [(a, b) for b in fiber[a]]}
                   == {0, 1, 2} for j in range(3) for t in (0, 1))

    def test(a, b, c, d):
        return ((a[0] == 0) & (c[0] == 0)) ^ (b[1] == 1) ^ (d[1] == 2)

    cases = 0
    for f, g in product(fibers, repeat=2):
        mass = Fraction(sum(test(a, b, c, d) for a, c in product(states, repeat=2)
                            for b, d in product(f[a], g[c])), 12**2)
        for aa, cc in product(pairs, repeat=2):
            if sum(a[0] == 0 for a in aa) != 1 or sum(c[0] == 0 for c in cc) != 1:
                continue
            hits = 0
            for b0, b1, d0, d1 in product(f[aa[0]], f[aa[1]], g[cc[0]], g[cc[1]]):
                count = sum(test(aa[i], (b0, b1)[i], cc[j], (d0, d1)[j])
                            for i, j in product(range(2), repeat=2))
                assert count % 2 == 1
                hits += count
                cases += 1
            corner = Fraction(hits, 16*4)
            assert corner >= Fraction(1, 4)
            assert mass >= corner / 36  # The two prescribed cells have mass 1/36.
    print("Shared corner samples", cases)


def check_budgets():
    assert 2 + 9 + 16200*4 + 3 + 1 <= 100000
    assert 901*16200 + 3 <= 15000000
    # Rational margins for the exponents and the union bound of Section 6.1.
    assert -99*100 + 199*49 < -100
    assert 2*73 - 100 - 47 == -1
    assert Fraction(32, 12) == Fraction(8, 3) > Fraction(3, 2)
    assert Fraction(32, 8) > Fraction(8, 3)
    print("Budget and sampling margins passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_repairs()
    check_transcripts()
    check_corners()
    check_budgets()
