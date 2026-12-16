"""Finite tests for origins.tex. Python 3.10+ with assertions enabled."""

from fractions import Fraction
from random import Random


def ceil_log(x):
    return (x - 1).bit_length()


def budgets():
    cases = stages = 0
    for u in (4, 6, 8, 12, 24):
        for D in (150, 195, 300, 999, 3000):
            n, A = 1 << D, ceil_log(D)
            # Include the greatest admissible k for this (n,u).
            # The ceiling has downward jumps. Scan its integer values,
            # starting at the largest k, and use the exact budget in each.
            cap = (n >> 16) // ((1 + u) * A)
            for dyadic in range(2, D + 3):
                last = min(n, ((8 * n) - 1) >> dyadic, cap // dyadic)
                if last << dyadic >= 4 * n:
                    break
            else:
                raise AssertionError("No admissible interval")
            for k in (1 << ((D + 2) // 3), 1 << (D // 2), last):
                T = k * ceil_log((4 * n + k - 1) // k)
                assert ((1 + u) * T * A << 16) <= n
                g = ceil_log(2 * (k + 2))
                ell = 24 + 2 * u + ceil_log(g)
                h = ceil_log((T + g - 1) // g)
                K = k + h
                assert K <= 2 * k and K * 8192 < n
                assert T <= (g << h) < 2 * T
                mu = 1 << (h + ell)
                assert mu >= T << (24 + 2 * u)
                r = 1024 * (1 + u) * T
                assert 4 * A * r <= n // 16
                z = n // 5
                e = 2 + (z + r - 2) // (r - 1)
                e += 1 - e % 2
                assert (e - 4) * (r - 1) < z <= (e - 2) * (r - 1)
                assert r * e <= 2 * z + 4 * r

                b = D**3 - ell
                assert k > D**3 and r > D**3 and b > 0
                total = Fraction()
                produced = k - D**3
                count = 0
                while b:
                    remaining = b // 2
                    a = b - remaining
                    t = (64 * T + b) // (b + 1)
                    assert 64 * T <= t * (b + 1) <= 65 * T
                    # Check the moment estimates in logarithmic form. The
                    # first uses exp(1) < 3 and rounds its numerator up.
                    assert 4 * (ceil_log(12 * 65 * (b + 1)) - 24 - remaining) <= -(b + 1)
                    assert ceil_log(4 * e * t) + 2 * t * (a + ceil_log(b + 1) + u) <= r // 2 - 16 * T
                    total += Fraction(1, b + 1)
                    produced += a
                    count += 1
                    b = remaining
                assert total <= 2 and count <= 4 * A and produced == k - ell
                stages += count
                cases += 1
    print(f"Budgets, lengths and moment estimates passed for {cases} inputs and {stages} stages.")


def mul(x, y):
    """GF(256) with irreducible polynomial X^8 + X^4 + X^3 + X + 1."""
    out = 0
    while y:
        if y & 1:
            out ^= x
        x <<= 1
        if x & 256:
            x ^= 0x11B
        y >>= 1
    return out


F = range(256)
M = [[mul(x, y) for y in F] for x in F]
INV = [0] + [M[x].index(1) for x in range(1, 256)]
# E = GF(256)[v]/(v^3 - 3). The cubic has no root in the base field.
assert all(M[M[x][x]][x] != 3 for x in F)
ONE = (1, 0, 0)


def product(x, y):
    a, b, c = x
    d, e, f = y
    return (M[a][d] ^ M[3][M[b][f] ^ M[c][e]],
            M[a][e] ^ M[b][d] ^ M[3][M[c][f]],
            M[a][f] ^ M[b][e] ^ M[c][d])


def add(x, y):
    return tuple(a ^ b for a, b in zip(x, y))


def scale(x, c):
    return tuple(M[a][c] for a in x)


def frobenius(x):
    for _ in range(8):
        x = product(x, x)
    return x


def orbit(x):
    y = frobenius(x)
    z = frobenius(y)
    assert frobenius(z) == x
    return x, y, z


def trace_inverse(x):
    _, y, z = orbit(x)
    numerator = product(y, z)
    norm, b, c = product(numerator, x)
    assert norm and b == c == 0
    inverse = scale(numerator, INV[norm])
    assert product(x, inverse) == ONE
    a, b, c = orbit(inverse)
    trace, s, t = add(a, add(b, c))
    assert s == t == 0
    return trace


def tags_and_bias():
    a, b, c = orbit((1, 1, 1))
    assert add(a, add(b, c)) == ONE
    # In the conjugate basis a,b,c the coordinates are (128,0,w).
    tags = [add(scale(a, 128), scale(c, w)) for w in range(128)]
    poles = set()
    for tag in tags:
        for x in orbit(tag):
            assert x[1:] != (0, 0)
            for shift in F:
                poles.add(add(x, (shift, 0, 0)))
    assert len(poles) == 128 * 3 * 256
    print(f"All {len(poles)} translated conjugates are distinct and outside GF(256).")

    # Fully evaluate the trace of the reciprocal, then test selected
    # parities against the stated bound with independent point shifts.
    table = [[trace_inverse(add(x, (u, 0, 0))) for u in F] for x in tags]
    rng = Random(94)
    checks = 0
    for size in (1, 2):
        for _ in range(512):
            indices = rng.sample(range(128), size)
            shifts = [rng.randrange(256) for _ in indices]
            masks = [rng.randrange(1, 256) for _ in indices]
            values = zip(indices, shifts, masks)
            signs = [1] * 256
            for i, shift, mask in values:
                for u in F:
                    if (mask & table[i][u ^ shift]).bit_count() & 1:
                        signs[u] *= -1
            assert abs(sum(signs)) <= 2 * 3 * size * 16
            checks += 1
    print(f"Checked {checks} nontrivial parities by averaging over every origin.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    budgets()
    tags_and_bias()
