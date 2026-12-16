"""Small exact checks for shear.tex. No asymptotic parameters are simulated."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product


def mul(x, y):
    """Multiplication over F_4 modulo X^2 + X + 1."""
    u = x << 1
    return (x if y & 1 else 0) ^ ((u ^ (7 if u >= 4 else 0)) if y & 2 else 0)


def bit(x, j):
    return x >> j & 1


def split(x):
    # The physical pair is (q, q+t). Use t and q as linear coordinates.
    s, h, q = x & 15, bit(x, 4), bit(x, 8)
    t, c, w = bit(x, 5) ^ q, bit(x, 6), bit(x, 7)
    return s, h, t, c, w, q, x >> 9


def pack(s, h, t, c, w, q, b):
    return s | h << 4 | (t ^ q) << 5 | c << 6 | w << 7 | q << 8 | b << 9


def gamma(x):
    s, h, _, c, _, _, b = split(x)
    return b ^ (s & 3 if h else 0) ^ ((s >> 2) ^ h if c else 0)


def embed(s, h, u):
    return pack(0, 0, 0, 0, (u & s).bit_count() & 1, bit(u, h), u)


def project(x):
    s, h = split(x)[:2]
    return x ^ embed(s, h, gamma(x))


def quotient(x):
    s, h, t, c, w, _, b = split(x)
    return pack(s, h, t, c, w, 0, b)


def last(x):
    s, h, t, c, w, _, b = split(x)
    return mul(t + 2*w, h + 2*c) ^ b ^ (s & 3)


def encode(x):
    s, h, t, c, w, q, _ = split(project(x))
    l = s & 3
    vprime = mul(l or 1, s >> 2)
    result = gamma(x) ^ last(project(x))
    # Reorder into prefix, tag (raw seed bit and marker), remainder.
    return (h, t, result & 1), (vprime & 1, result >> 1), (l, vprime >> 1, c, w, q)


def decode(prefix, tag, rest):
    h, t, z = prefix
    index, marker = tag
    l, upper, c, w, q = rest
    # In F_4 the inverse of a nonzero element is its square.
    v = mul(mul(l or 1, l or 1), index + 2*upper)
    s = l + 4*v
    x0 = pack(s, h, t, c, w, q, 0)
    px = x0 ^ (gamma(x0) << 9)
    return px ^ embed(s, h, (z + 2*marker) ^ last(px))


def transport():
    images = set()
    tests = changes = 0
    for x in range(2048):
        s, h, t, c, _, _, _ = split(x)
        p = project(x)
        assert split(p)[:4] == (s, h, t, c)
        assert project(p) == p and gamma(p) == 0
        for u in range(4):
            assert gamma(x ^ embed(s, h, u)) == gamma(x) ^ u
            assert project(x ^ embed(s, h, u)) == p
        image = encode(x)
        assert decode(*image) == x
        images.add(image)
        # A swap adds a simultaneous flip of the pair when t=1.
        for v, w, q, swap in product(range(2), repeat=4):
            shift = pack(0, 0, v, 0, w, q, 0)
            moved = x ^ shift ^ pack(0, 0, 0, 0, 0, t & swap, 0)
            assert gamma(moved) == gamma(x)
            assert quotient(project(moved)) == quotient(p) ^ quotient(shift)
            assert last(project(moved)) == last(p ^ shift)
            assert encode(moved)[0][1] == t ^ v
            changes += t & swap
            tests += 1
    assert len(images) == 2048
    print(f"Permutation: {len(images)} inversions, {tests} transports, {changes} active swaps")


def interpolation():
    # Two distinct identifiers times two common words. Vary the argument
    # shifts, the prescribed bits and the marker translations separately.
    checks = 0
    for d in product(range(2), repeat=2):
        arguments = [2*i + (w ^ d[i]) for w, i in product(range(2), repeat=2)]
        values = []
        for coeff in product(range(4), repeat=4):
            image = []
            for x in arguments:
                y = 0
                for c in coeff:
                    y = mul(x, y) ^ c
                image.append(y)
            values.append(tuple(image))
        assert len(set(values)) == 256
        for target in product(range(2), repeat=2):
            for mask in product(range(2), repeat=2):
                counts = Counter()
                for row in values:
                    outcome = []
                    for w in range(2):
                        markers = [row[2*w+i] >> 1 ^ mask[i] for i in range(2)
                                   if row[2*w+i] & 1 == target[i]]
                        outcome.append((len(markers), len(set(markers))))
                    counts[tuple(outcome)] += 1
                    checks += 1
                law = {(0, 0): 4, (1, 1): 8, (2, 1): 2, (2, 2): 2}
                assert counts == {(a, b): law[a]*law[b] for a, b in product(law, repeat=2)}
    print(f"Interpolation: {checks} translated evaluations of two lists")


def permutation(x):
    # A separate six-bit example with one bit each of F and G,
    # two address bits and two unused bits. Each round is invertible.
    u, v = divmod(x, 8)
    for constant in (0, 3, 5, 1, 6):
        u, v = v, u ^ ((v*v + 3*v + constant) ^ (v >> 1)) % 8
    z = 8*u + v
    return z >> 5, bit(z, 4), (z >> 2) & 3, z & 3


def adaptive():
    xs = tuple(range(64))
    js = frozenset(range(6))
    phi = [permutation(x) for x in xs]
    assert len(set(phi)) == 64
    F = [f for f, g, i, r in phi]
    tags = [(i, g) for f, g, i, r in phi]

    def read(face, j, b):
        return tuple(x for x in face if bit(x, j) == b)

    def max_tree(depth, score):
        @lru_cache(None)
        def solve(face, unused, levels):
            if levels == 0:
                return score(face)
            return max(sum(solve(read(face, j, b), unused - {j}, levels - 1)
                           for b in range(2)) for j in unused)
        return solve(xs, js, depth)

    def advantage(outputs, size):
        # At a leaf, accept exactly when the ideal mass exceeds real mass.
        return Fraction(sum(max_tree(3, lambda face:
                            max(0, len(face)//size - sum(outputs[x] == y for x in face)))
                            for y in range(size)), 64)

    def duplicates(face, y):
        selected = [tags[x] for x in face if F[x] == y]
        return len(selected) - len(set(selected))

    base = advantage(F, 2)
    # This is the worst expected duplicate charge divided by mu_r.
    charge = Fraction(sum(max_tree(2, lambda face: duplicates(face, y))
                          for y in range(2)), 64)
    tables = list(product(range(2), repeat=4))
    outputs = []
    for table in tables:
        images = [(f, g ^ table[i], i, r) for f, g, i, r in phi]
        assert len(set(images)) == 64
        assert [(f, v ^ table[i], i, r) for f, v, i, r in images] == phi
        assert set(Counter((f, v, i) for f, v, i, r in images).values()) == {4}
        outputs.append([2*f + v for f, v, i, r in images])

    # Exhaust every two-read face, last query, leaf labelling and target.
    # Record the smallest simultaneous additive slack for each table.
    tests = strict = 0
    slack = [0]*len(tables)
    for j, k in combinations(js, 2):
        for a, b, y in product(range(2), repeat=3):
            face = read(read(xs, j, a), k, b)
            cost = duplicates(face, y)
            for pos, labels in product(js - {j, k}, range(4)):
                accepted = [x for x in face if F[x] == y and bit(labels, bit(x, pos))]
                sets = [set() for _ in range(4)]
                for x in accepted:
                    i, g = tags[x]
                    sets[i].add(g)
                unique = sum(map(len, sets))
                assert 0 <= len(accepted) - unique <= cost
                for suffix in range(2):
                    hits = []
                    for t, table in enumerate(tables):
                        count = sum((table[i] ^ suffix) in sets[i] for i in range(4))
                        direct = sum(outputs[t][x] == 2*y + suffix for x in accepted)
                        assert count <= direct
                        slack[t] = max(slack[t], unique - 2*count)
                        assert len(accepted) - cost - slack[t] <= 2*direct
                        hits.append(count)
                        tests += 1
                        strict += count < direct
                    assert 2*sum(hits) == len(tables)*unique
    gaps = [advantage(out, 4) for out in outputs]
    # mu = 2^(r+ell) = 4, and slack is twice the additive error in (4).
    assert all(gap <= base + charge + Fraction(s, 8) for gap, s in zip(gaps, slack))
    assert strict > 0
    print(f"Table: {len(tables)} balanced permutations, {tests} hit comparisons, "
          f"{strict} strict inequalities")
    print(f"Adaptive: prefix gap {base}, duplicate charge {charge}, "
          f"full gaps {min(gaps)} to {max(gaps)}")


if __name__ == "__main__":
    transport()
    interpolation()
    adaptive()
