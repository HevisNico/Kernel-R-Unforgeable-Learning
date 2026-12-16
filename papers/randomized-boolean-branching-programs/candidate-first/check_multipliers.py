"""Finite checks for A limit for Reed--Solomon swap masks, Python 3.10+.

These use exact arithmetic. No enumeration here is part of the encoder.
"""
from fractions import Fraction
from itertools import combinations, product

from check_rank import basis, rank, span


def generated(vectors):
    return frozenset(span(basis(vectors)))


def subspaces(n):
    spaces = {frozenset([0])}
    for v in range(1, 1 << n):
        spaces.update([W | {w ^ v for w in W} for W in spaces if v not in W])
    return sorted(spaces, key=lambda W: (len(W), sorted(W)))[1:]


def check_minimum_growth():
    # Powers of the companion of X^5 + X^2 + 1 over the binary field.
    def step(v):
        return (v << 1) ^ (37 if v & 16 else 0)

    orbit = [1]
    for _ in range(30):
        orbit.append(step(orbit[-1]))
    assert len(set(orbit)) == 31 and step(orbit[-1]) == 1
    index = {x: j for j, x in enumerate(orbit)}

    def apply(powers, W):
        return generated(orbit[(index[x] + p) % 31]
                         for p in powers for x in W if x)

    def dim(W):
        return len(W).bit_length() - 1

    spaces = subspaces(5)
    inside = {V: [W for W in spaces if W <= V] for V in spaces}
    checks = strict = 0
    for A in [(0, 1), (0, 3, 5), (1, 6, 12)]:
        ratio = {W: Fraction(dim(apply(A, W)), dim(W)) for W in spaces}
        for B in [(0, 1), (2, 4), (0, 7, 10)]:
            after = {W: ratio[apply(B, W)] for W in spaces}
            for V in spaces:
                theta = min(ratio[W] for W in inside[V])
                for W in inside[V]:
                    if ratio[W] == theta:
                        assert after[W] <= theta
                        strict += after[W] < theta
                        checks += 1
    print(f"Minimum growth: {len(spaces)} nonzero subspaces, "
          f"{checks} minimizer checks, {strict} strict")


def check_digits():
    stages = positions = 0
    for a in range(1, 15):
        q = 1 << a
        for b in range(2, a + 1):
            # Smallest r for which ceil(log(2q/r)) = b.
            r = 2 * q >> b
            for i in range(a // b):
                p = 1 << (i * b)
                twist = 1 << (a - (i + 1) * b)
                length = q >> b
                assert (p - 1) * twist + length - 1 < r
                exponents = {(p * j + (p << b) * k) * twist % (q - 1)
                             for j in range(1 << b) for k in range(length)}
                assert exponents == set(range(q - 1))
                stages += 1
                positions += q
    print(f"Complementary digits: {stages} stages, {positions} exponents")


def check_noncyclic():
    # Nonzero points of GF(64), omitting 3 points. X^6 + X + 1 is primitive.
    powers = [1]
    for _ in range(63):
        x = powers[-1]
        powers.append((x << 1) ^ (67 if x & 32 else 0))
    assert powers[63] == 1 and len(set(powers[:63])) == 63
    log = {x: j for j, x in enumerate(powers[:63])}
    mul = [[powers[(log[x] + log[y]) % 63] if x and y else 0
            for y in range(64)] for x in range(64)]

    def field_rank(rows):
        pivots = {}
        for v in rows:
            for j in range(len(v)):
                x = v[j]
                if not x:
                    continue
                if j not in pivots:
                    inv = powers[-log[x] % 63]
                    pivots[j] = [mul[inv][y] for y in v]
                    break
                v = [y ^ mul[x][z] for y, z in zip(v, pivots[j])]
        return len(pivots)

    positions = [j for j in range(63) if j not in (2, 7, 29)]
    def tr(j):
        v = 0
        for l in range(6):
            v ^= powers[(j << l) % 63]
        assert v in (0, 1)
        return v

    # r = 16, b = 3. Products lie in the degree < 48 evaluation
    # code C, so dim C[S] <= (48/60)|S|, including after weighting.
    masks = {u: [tr(j + log[u]) for j in positions] for u in range(1, 64)}
    def shifted(E, shifts):
        return [[mul[z][powers[j * h % 63]] for z, j in zip(row, positions)]
                for row in E for h in shifts]

    tests = stages = 0
    C = shifted([[1] * 60], range(48))
    assert field_rank(C + shifted(masks.values(), range(16))) == 48
    for u in range(1, 64):
        # One-dimensional binary mask subspace at every trace phase.
        E = [masks[u]]
        assert E[0][1:] + E[0][:1] != E[0]
        dims = [field_rank(shifted(E, range(k))) for k in (1, 8, 64)]
        for j in range(2):
            assert 5 * dims[j] <= 4 * dims[j + 1]
            stages += 1
        assert dims[2] == sum(E[0])
        tests += 1
    for d in range(2, 7):
        E = [masks[1 << j] for j in range(d)]
        dims = [field_rank(shifted(E, range(k))) for k in (1, 8, 64)]
        assert dims[0] == d
        for j in range(2):
            assert 5 * dims[j] <= 4 * dims[j + 1]
            stages += 1
        tests += 1
    print(f"Punctured field: {tests} binary spaces, {stages} growth checks")


def check_quotient():
    # Four blocks of two pairs. One lane is constant and one unrestricted.
    # Three observed blocks test two independent relations on the quotient.
    def quotient(z, forms):
        v = [((z >> (2 * j)) & row).bit_count() & 1
             for j, row in enumerate(forms)]
        return sum((v[i] ^ v[0]) << (i - 1) for i in range(1, 4))

    def restricted(q, blocks):
        lane = q << 1
        i, j, k = blocks
        return (((lane >> i) ^ (lane >> j)) & 1) | (
            (((lane >> i) ^ (lane >> k)) & 1) << 1)

    charts = 0
    for forms in product(range(1, 4), repeat=4):
        for blocks in combinations(range(4), 3):
            values = [restricted(quotient(z, forms), blocks) for z in range(256)]
            assert [values.count(u) for u in range(4)] == [64] * 4
            for z in range(256):
                assert values[z] == values[z ^ (3 << (2 * (6 - sum(blocks))))]
            charts += 1
    # Change quotient coordinates by every invertible 3 by 3 matrix.
    # A test can be correlated with another arrangement's test.
    lifts = 0
    for cols in product(range(1, 8), repeat=3):
        if rank(cols) < 3:
            continue
        for blocks in combinations(range(4), 3):
            assert rank(restricted(x, blocks) for x in cols) == 2
            lifts += 1
    tables = [((1, 2, 1, 3), (0, 1, 2), 5), ((2, 2, 3, 1), (0, 2, 3), 7)]
    mass = 0
    for z in range(256):
        real = [quotient(z, forms) ^ off for forms, _, off in tables]
        accepts = {y for y in range(8)
                   if any(restricted(y ^ q, blocks) == 0
                          for q, (_, blocks, _) in zip(real, tables))}
        assert real[z.bit_count() & 1] in accepts
        assert len(accepts) <= 4
        mass += len(accepts)
    print(f"Quotient test: {charts} block charts, {lifts} lift checks, "
          f"real 256/256, ideal {mass}/2048")


if __name__ == "__main__":
    check_minimum_growth()
    check_digits()
    check_noncyclic()
    check_quotient()
