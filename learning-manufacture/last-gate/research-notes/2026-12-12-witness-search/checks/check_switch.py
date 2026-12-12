"""Independent exact checks for Switching the hidden letters and Paired products.

Run with Python 3.10+ and assertions enabled. Only the group calculation
exhausts the actual A5 instances of the finite lemma. The other checks
exercise small models of the slice and circuit arguments.
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, perm


def insert(basis, column):
    while column:
        pivot = column.bit_length() - 1
        if not basis[pivot]:
            basis[pivot] = column
            return 1
        column ^= basis[pivot]
    return 0


def check_group():
    def even(g):
        return sum(a > b for a, b in combinations(g, 2)) % 2 == 0

    group = [g for g in permutations(range(5)) if even(g)]
    index = {g: i for i, g in enumerate(group)}
    mul = [[index[tuple(g[j] for j in h)] for h in group] for g in group]
    e, u = index[tuple(range(5))], index[(1, 2, 0, 3, 4)]
    assert len(group) == 60 and e == 0 and mul[mul[u][u]][u] == e
    tau = list(range(60))
    tau[e], tau[u] = u, e

    # Keep both identity coordinates. Even parity in each channel gives
    # an upper bound of 59 + 59, so stopping at that rank is exact.
    base, *others = [i for i in range(60) if tau[i] == i]

    def channel(s, g, h):
        x, y = mul[g][s], mul[base][s]
        return ((1 << mul[x][h]) ^ (1 << mul[x][base]) ^
                (1 << mul[y][h]) ^ (1 << mul[y][base]))

    columns = [[channel(s, g, h) for g, h in product(others, repeat=2)]
               for s in range(60)]
    assert all(v.bit_count() % 2 == 0 for row in columns for v in row)
    pairs = 0
    for s, t in combinations(range(60), 2):
        basis = [0] * 120
        rank = 0
        for a, b in zip(columns[s], columns[t]):
            rank += insert(basis, a | (b << 60))
            if rank == 118:
                break
        assert rank == 118, (s, t, rank)
        pairs += 1
    assert pairs == 1770
    print("A5 pairs", pairs, "all ranks 118")

    counts = {(e, e): 1}
    sizes = []
    for length in range(1, 10):
        following = {}
        for (x, y), count in counts.items():
            for a, b in enumerate(tau):
                key = mul[x][a], mul[y][b]
                following[key] = following.get(key, 0) + count
        counts = following
        assert sum(counts.values()) == 60**length
        sizes.append(len(counts))
    assert sizes == [60, 284, 1404, 2916] + [3600] * 5
    assert 2 * sizes[3] > 3600 and min(counts.values()) >= 1
    print("Paired product sizes", sizes[:5], "minimum ninth multiplicity",
          min(counts.values()))

def check_slice():
    # Three letters, two copies each. Encode evaluations by one bit per word.
    omega = [w for w in product(range(3), repeat=5)
             if [w.count(i) for i in range(3)] == [1, 2, 2]]
    assert len(omega) == 30
    code = {0}
    for v in [(1 << len(omega)) - 1] + [
            sum((w[i] == a) << j for j, w in enumerate(omega))
            for i, a in product(range(5), (1, 2))]:
        code |= {x ^ v for x in code}
    distance = min(v.bit_count() for v in code if v)
    assert (len(code), distance) == (512, 6)
    assert Fraction(distance, len(omega)) >= Fraction(perm(1, 1)**2, perm(5, 2))
    print("Three-letter affine words", len(code), "minimum weight", distance)

    # Reproduce evaluation at the all-zero word using two replacement
    # steps. The pinned position is omitted. Monomials on letters 1, 2
    # together with the constant span every polynomial of degree < K.
    for k in (1, 2, 4):
        for j in range(k):
            assert comb(2*k-1-j, k-j) % 2 == (j == 0)
        positions = set(range(3*k-1))
        leaves = [(set(a), set(b)) for a in combinations(range(2*k-1), k)
                  for b in combinations(sorted(positions.difference(a)), k)]
        assert len(leaves) == comb(2*k-1, k)**2
        indicators = {(i, a): sum((i in row[a]) << j for j, row in enumerate(leaves))
                      for i in positions for a in range(2)}
        tested = 0
        for degree in range(k):
            for support in combinations(sorted(positions), degree):
                for letters in product(range(2), repeat=degree):
                    column = (1 << len(leaves)) - 1
                    for key in zip(support, letters):
                        column &= indicators[key]
                    assert column.bit_count() % 2 == (degree == 0)
                    tested += 1
        print("Interpolation K", k, "leaves", len(leaves), "monomials", tested)


def check_proxies():
    # Paired bits with one retained product r and one skipped product w.
    # Their changes are xy and xy+x. On the selector x=0 both agree
    # with their proxies. Off the selector, the proxy for w can fail.
    selected = failures = 0
    for x, y, z in product(range(2), repeat=3):
        first, second = z, z ^ x
        r, other_r = first & y, second & y
        w, other_w = (first ^ r) & (1 ^ y), (second ^ other_r) & (1 ^ y)
        assert r ^ other_r == x*y and w ^ other_w == x ^ x*y
        selector = 1 ^ x
        d_left, d_right, d_out = x ^ 0, 0, x
        assert selector * d_out * (1 ^ d_left) * (1 ^ d_right) == 0
        if selector:
            selected += 1
            assert r == other_r and w ^ other_w == x
        failures += (w ^ other_w) != x
    assert (selected, failures) == (4, 2)

    # Check polarization, including the uncontrolled common component
    # gamma*U, for every multilinear quadratic in three variables.
    points = range(8)
    pairs = list(combinations(range(3), 2))
    checked = 0
    for mask in range(128):
        def evaluate(v):
            features = 1 | (v << 1)
            for k, (i, j) in enumerate(pairs):
                features |= (((v >> i) & (v >> j)) & 1) << (4 + k)
            return (mask & features).bit_count() & 1

        values = list(map(evaluate, points))
        for d in points:
            bd = 0
            for k, (i, j) in enumerate(pairs):
                if mask >> (4+k) & 1:
                    bd ^= ((d >> i & 1) << j) ^ ((d >> j & 1) << i)
            for beta, u in product(points, repeat=2):
                predicted = values[d] ^ values[0] ^ ((beta & bd).bit_count() & 1)
                factor = (u & bd).bit_count() & 1
                for gamma in (0, 1):
                    v = beta ^ (gamma * u)
                    assert values[v] ^ values[v ^ d] == predicted ^ (gamma * factor)
                    checked += 1
    print("Selector states", selected, "off-selector failures", failures,
          "polarization cases", checked)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run these checks.")
    check_group()
    check_slice()
    check_proxies()
