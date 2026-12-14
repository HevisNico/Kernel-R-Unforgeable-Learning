"""Small exact checks for coordinates.md. Python 3.10+, standard library."""
from collections import Counter
from itertools import combinations, product
from math import prod

TRITS = range(3)
FUNCTIONS = list(product(TRITS, repeat=3))
PAIRS = list(combinations(TRITS, 2))


def recurrence():
    # All unary functions, including non-permutations, in the triangular map.
    cases = 0
    for g in FUNCTIONS:
        seen = set()
        for y in product(TRITS, repeat=5):
            z = tuple((v - g[u]) % 3 for u, v in zip((0,) + y, y))
            assert z not in seen
            seen.add(z)
            x = [0]
            for w in z:
                x.append((w + g[x[-1]]) % 3)
            assert tuple(x[1:]) == y
            cases += 1
    print("Triangular inversions", cases, "unary trit functions", len(FUNCTIONS))


def deficit():
    # Uniform leg on a subset of a ternary cube. Freeze the last trit,
    # reveal a random containing pair on each of the first two trits.
    # Include every nonempty two-trit leg, then examples with all
    # three possible frozen symbols. Compare products, avoiding logs.
    points = list(product(TRITS, repeat=2))
    cases = 0
    for mask in range(1, 1 << len(points)):
        leg = [x for i, x in enumerate(points) if mask >> i & 1]
        for freeze in (False, True):
            if freeze:
                words = [x + (0,) for x in leg]
                words += [x + (1,) for x in points if x not in leg]
                words += [x + (2,) for x in points if x[0] == x[1]]
            else:
                words = leg
            # A reveal names the omitted symbol at each active coordinate.
            freq = Counter((w[2:], a, b) for w in words
                           for a, b in points if a != w[0] and b != w[1])
            total = len(words) * 4
            assert freq.total() == total
            assert max(freq.values()) <= 4
            # E log(4 / posterior size) <= log(3^dimension / leg size).
            assert ((4 * len(words))**total <=
                    (3**len(words[0]))**total * prod(v**v for v in freq.values()))
            cases += 1
    print("Conditional deficit inequalities", cases)


def phases():
    # Three active trits per leg. Map each active trit z and its frozen
    # neighbour w to (z,w-g(z)). Use a quadratic with cross terms
    # sum z_i z'_i + sum (w_i-g(z_i)) z'_{i+1}. The induced cross
    # matrix on pairs is upper triangular with nonzero diagonal.
    t = 3
    triples = list(product(PAIRS, repeat=t))
    cases = 0
    max_square = 0
    for g in FUNCTIONS:
        for row in triples:
            lifts = []
            for i, (a, b) in enumerate(row):
                cols = [(z, (i - g[z]) % 3) for z in TRITS]
                delta = tuple((v-u) % 3 for u, v in zip(cols[a], cols[b]))
                assert delta[0] != 0
                assert tuple((u + v) % 3 for u, v in zip(cols[a], delta)) == cols[b]
                lifts.append((cols[a], cols[b]))
            # Precompute sum over the left choices for each right word.
            vals = {}
            for y in product(TRITS, repeat=t):
                hist = [0, 0, 0]
                for x in product(*lifts):
                    val = sum(z * u + f * v for (z, f), u, v in zip(x, y, y[1:] + (0,)))
                    hist[val % 3] += 1
                vals[y] = hist
            for col in triples:
                counts = [sum(h) for h in zip(*(vals[y] for y in product(*col)))]
                assert sum(counts) == 4**t
                # |a+b*omega+c*omega^2|^2 with omega^3=1.
                a, b, c = counts
                square = a*a + b*b + c*c - a*b - a*c - b*c
                assert square <= (3**t) * (4**t)
                max_square = max(max_square, square)
                cases += 1
    print("Quadratic phase checks", cases, "largest squared sum", max_square,
          "rank bound", (3**t) * (4**t))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    recurrence()
    deficit()
    phases()
