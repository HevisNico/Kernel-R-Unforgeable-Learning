"""Run with Python 3.10+ and assertions enabled."""

from collections import Counter
from itertools import combinations, permutations, product
from math import log2

from tables import check_tables
from wires import check_dags, check_masks


def entropy(values):
    counts = Counter(values)
    n = sum(counts.values())
    return sum((c / n) * log2(n / c) for c in counts.values())


def divergence(p, q):
    return sum(x * log2(x / y) for x, y in ((p, q), (1-p, 1-q)) if x)


def check_constants():
    # Coefficients and asymptotic rates only. These are not finite size bounds.
    theta = 53 / 59
    for a in (26, 27, 30, 60, 100):
        k = 3 * (a - 1)
        K = k / a
        r = 1 - (4 * theta - 1) / K
        rate = 0 if r <= 0.1 / (59 / 60) else r * divergence(0.1 / r, 59 / 60) / k
        assert (rate > 0) == (a >= 27)
        print(f"a={a}, k={k}: missing fraction {r:.9f}, min-entropy coefficient {rate:.10f}")


def check_charges():
    # Test the reference-symbol and index charges on the full law of
    # every nonempty subset of three bits, including arbitrary reference bits.
    rows = list(combinations(range(3), 2))
    words = list(product(range(2), repeat=3))
    columns = [sum((z[i] ^ z[j]) << t for t, z in enumerate(words)) for i, j in rows]
    local = pooled = 0
    for mask in range(1, 256):
        indices = [i for i in range(8) if mask >> i & 1]
        hidden = [words[i] for i in indices]
        previous = 0.0
        charges = []
        for j in range(3):
            current = entropy(z[:j+1] for z in hidden)
            charges.append(1 - current + previous)
            previous = current
        for num in range(1, 4):
            for subset in combinations(range(3), num):
                cost = len(subset) - entropy(tuple(z[i] for i in subset) for z in hidden)
                assert cost <= sum(charges[i] for i in subset) + 1e-10
                local += 1
        for i, j, last in permutations(range(3)):
            # Two fresh rows, then a row inside the union. The last
            # product is determined by the first two.
            assert columns[i] ^ columns[j] == columns[last]
            data = [((columns[i] >> t) & 1, (columns[j] >> t) & 1) for t in indices]
            deficit = 2 - entropy(data)
            assert deficit <= sum(charges) + 1e-10
            divs = [divergence(h / len(hidden), 0.5) for h in range(len(hidden)+1)]
            for center in range(256):
                charge = sum(divs[((columns[c] ^ center) & mask).bit_count()] for c in (i, j))
                assert charge <= 1 + deficit + 1e-10
                pooled += 1
    print(f"Binary probes: {local} subset charges and {pooled} reference inequalities")


def check_group():
    # Noncommutative products. Each of the three rows has a fresh index.
    group = list(permutations(range(3)))
    symbols = range(len(group))
    mul = [[group.index(tuple(x[i] for i in y)) for y in group] for x in group]
    rows = [(0, 1, 2), (1, 3, 0), (4, 3, 2)]
    seen = set()
    for row in rows:
        assert set(row) - seen
        seen.update(row)
    counts = Counter()
    for z in product(symbols, repeat=5):
        counts[tuple(mul[mul[z[i]][z[j]]][z[k]] for i, j, k in rows)] += 1
    assert len(counts) == 216 and set(counts.values()) == {36}
    print("S3: 7776 histories, 216 distinct triples, all fibers have size 36")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_constants()
    check_charges()
    check_group()
    check_tables(entropy, divergence)
    check_dags()
    check_masks()
