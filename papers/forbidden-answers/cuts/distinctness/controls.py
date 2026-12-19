"""Independent finite tests for the two transfers in the note."""

from collections import Counter, defaultdict
from itertools import permutations, product
from math import factorial


def grid(k):
    """Row paths on sheet 0, column paths on sheet 1, plus the crossing edges."""
    d = (2 * k - 2).bit_length()

    def label(i, j, sheet):
        a, b = i ^ (i >> 1), j ^ (j >> 1)
        return (((a << d) | b) << 1) | sheet

    adj = defaultdict(list)
    for i, j in product(range(k), repeat=2):
        a = label(2 * i, 2 * j, 0)
        b = label(2 * i, 2 * j, 1)
        adj[a].append((b, (i, j)))
        for delta in (-1, 1):
            if 0 <= 2 * j + delta < 2 * k - 1:
                adj[a].append((label(2 * i, 2 * j + delta, 0), None))
            if 0 <= 2 * i + delta < 2 * k - 1:
                adj[label(2 * i + delta, 2 * j, 1)].append((b, None))
    s = 2 * k * k - k
    w = (2 * s - 1).bit_length()
    white = {b for edges in adj.values() for b, _ in edges}
    assert len(white) == len(adj) == s and not white.intersection(adj)
    assert 2 * d + 1 <= 2 * w and 2 * s <= 1 << w
    for a, edges in adj.items():
        assert len(edges) == len({b for b, _ in edges}) <= 3
        assert all((a ^ b).bit_count() == 1 for b, _ in edges)
    return w, adj, white


def matchings(adj):
    """Enumerate matches without assuming the row/column correspondence."""
    def visit(remaining, used, terms):
        if not remaining:
            yield tuple(sorted(terms))
            return
        a = min(remaining, key=lambda x: sum(b not in used for b, _ in adj[x]))
        for b, ij in adj[a]:
            if b not in used:
                yield from visit(remaining - {a}, used | {b},
                                 terms if ij is None else terms + [ij])

    return Counter(visit(set(adj), set(), []))


def tiny_extension():
    """Compute every multilinear coefficient after the two-by-two pinning."""
    w, adj, white = grid(2)
    s = len(adj)
    live = [(a, b, ij) for a in adj for b, ij in adj[a]]
    extra = [x for x in range(1 << (2 * w)) if x not in adj and x not in white]
    pins = list(adj) + extra[:(1 << w) - 2 * s]
    coeffs = []
    for mask in range(1 << len(live)):
        words = {x: x for x in adj}
        for j, (a, b, _) in enumerate(live):
            if mask & (1 << j):
                words[a] ^= a ^ b
        records = pins + list(words.values())
        coeffs.append(int(len(set(records)) == len(records)))
    for j in range(len(live)):
        for mask in range(len(coeffs)):
            if mask & (1 << j):
                coeffs[mask] -= coeffs[mask ^ (1 << j)]
    seen = Counter()
    for mask, coefficient in enumerate(coeffs):
        if coefficient and mask.bit_count() <= s:
            assert mask.bit_count() == s
            term = tuple(sorted(ij for j, (_, _, ij) in enumerate(live)
                                if ij is not None and mask & (1 << j)))
            seen[term] += coefficient
    assert seen == Counter({((0, 0), (1, 1)): 1, ((0, 1), (1, 0)): 1})
    return len(coeffs)


def check_permanent():
    print(f"k=2: all {tiny_extension()} coefficients checked, first nonzero degree 6,"
          " both permanent terms have coefficient 1")
    counts = []
    for k in range(1, 7):
        _, adj, _ = grid(k)
        terms = matchings(adj)
        assert terms == Counter(tuple(enumerate(p)) for p in permutations(range(k)))
        assert len(terms) == factorial(k)
        counts.append(len(terms))
    print(f"Grid matchings for k=1 through 6: {counts}, one per permutation")


def check_group(size, even, n, arity):
    def parity(p):
        return sum(x > y for i, x in enumerate(p) for y in p[i + 1:]) % 2

    elements = [p for p in permutations(range(size)) if not even or not parity(p)]
    q = len(elements)
    index = {x: i for i, x in enumerate(elements)}
    mul = [[index[tuple(a[i] for i in b)] for b in elements] for a in elements]
    assert q == (60 if even else 6)
    scopes = list(permutations(range(n), arity))

    def image(z):
        out = []
        for scope in scopes:
            y = z[scope[0]]
            for i in scope[1:]:
                y = mul[y][z[i]]
            out.append(y)
        return tuple(out)

    fibers = defaultdict(list)
    for z in product(range(q), repeat=n):
        fibers[image(z)].append(z)
    # A common right factor has a unique value given the two first letters.
    for words in fibers.values():
        reference = words[0]
        for z in words:
            d = mul[reference[0]].index(z[0])
            assert all(mul[a][d] == b for a, b in zip(reference, z))
        assert len({z[0] for z in words}) == len(words)
    name = "A5" if even else "S3"
    biggest = max(map(len, fibers.values()))
    print(f"{name}, n={n}, arity={arity}: {q**n} witnesses, {len(fibers)} images,"
          f" largest fiber {biggest}, one minimum first letter per fiber")


def check_fibers():
    check_group(3, False, 4, 2)
    check_group(3, False, 4, 3)
    check_group(5, True, 3, 2)
    # Parity of the extensions of a guessed answer bit to an oracle call.
    for actual, guessed in product(range(2), repeat=2):
        extensions = (1 - guessed) + actual
        assert extensions % 2 == (actual == guessed)


# F4 with a^2 = a + 1 and basis (1, a). Addition is XOR.
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))


def injection_sum(rows):
    """Sum the weights of injections by scanning the values, one at a time."""
    sums = [1] + [0] * ((1 << len(rows)) - 1)
    for col in zip(*rows):
        for used in reversed(range(len(sums))):
            for i, v in enumerate(col):
                if not (used >> i) & 1:
                    sums[used | (1 << i)] ^= MUL[sums[used]][v]
    return sums[-1]


def pfaffian(rows):
    """Numerical pivoting over F4, independent of the formal circuit argument."""
    h, q = len(rows), len(rows[0])
    size = h + q
    a = [[0] * size for _ in range(size)]
    for i, row in enumerate(rows):
        for j, p in enumerate(row):
            a[i][h + j] = a[h + j][i] = p
    for i, j in permutations(range(h, size), 2):
        a[i][j] = 1
    answer = 1
    for i in range(0, size, 2):
        j = next((k for k in range(i + 1, size) if a[i][k]), None)
        if j is None:
            return 0
        a[i + 1], a[j] = a[j], a[i + 1]
        for row in a:
            row[i + 1], row[j] = row[j], row[i + 1]
        v = a[i][i + 1]
        answer = MUL[answer][v]
        inverse = MUL[v].index(1)
        for u in range(i + 2, size):
            for w in range(u + 1, size):
                delta = MUL[a[i][u]][a[i + 1][w]] ^ MUL[a[i][w]][a[i + 1][u]]
                a[u][w] ^= MUL[inverse][delta]
                a[w][u] = a[u][w]
    return answer


def check_pfaffian():
    from random import Random

    rng = Random(260218)
    for w, count in [(1, 256), (2, 512)]:
        h = 1 << w
        b = 2 * w
        points = (product(range(4), repeat=4) if w == 1 else
                  ([rng.randrange(4) for _ in range(h * b)] for _ in range(count)))
        tested = 0
        for x in points:
            rows = []
            for i in range(h):
                row = []
                for v in range(h * h):
                    p = 1
                    for j in range(b):
                        p = MUL[p][x[i * b + j] ^ (1 - ((v >> j) & 1))]
                    row.append(p)
                rows.append(row)
            assert injection_sum(rows) == pfaffian(rows)
            tested += 1
        assert tested == count
        print(f"w={w}: injection sum and Pfaffian agree on {tested} points over F4")
