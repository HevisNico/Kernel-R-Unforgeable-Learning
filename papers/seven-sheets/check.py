"""Finite tests for the seven sheets and the two critical levels.

Permutations are image tuples on 0 through 6. Polynomial coefficients
are in ascending order. The proof of separation is analytic.

>>> compose(shift(2), shift(5)) == ID
True
>>> discriminant()
(0, -108, -27)
>>> critical_levels()
((1, 0), (-1, -4))
"""

from itertools import permutations, product


ID = tuple(range(7))


def require(condition):
    if not condition:
        raise ArithmeticError("check failed")


def shift(k):
    return tuple((i+k) % 7 for i in ID)


def compose(a, b):
    return tuple(a[j] for j in b)


def fixed(a):
    return any(i == j for i, j in enumerate(a))


def centralisers():
    """Enumerate all possible permutations with a fixed letter."""
    translations = {shift(i) for i in ID}
    candidates = [p for p in permutations(ID) if p != ID and fixed(p)]
    survivors = []
    for i in ID[1:]:
        g = shift(i)
        centraliser = {p for p in permutations(ID)
                       if compose(g, p) == compose(p, g)}
        require(centraliser == translations)
        survivors.append(sum(p in centraliser for p in candidates))
    require(not any(survivors))
    return len(candidates), len(translations), survivors


def basis_test():
    """Test all invertible changes of basis and nonzero characters mod 7."""
    chars = [(a, b) for a, b in product(ID, repeat=2) if a or b]
    matrices = killed = 0
    for u, v, w, z in product(ID, repeat=4):
        if (u*z-v*w) % 7 == 0:
            continue
        matrices += 1
        killed += sum((a*u+b*v) % 7 == (a*w+b*z) % 7 == 0 for a, b in chars)
    require((matrices, len(chars), killed) == (2016, 48, 0))
    return matrices, len(chars), killed


def multiply(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return tuple(out)


def discriminant():
    """Discriminant of X^3 - 3X + 2 + s."""
    out = [-27*x for x in multiply((2, 1), (2, 1))]
    out[0] -= 4*(-3)**3
    return tuple(out)


def critical_levels():
    """Critical X, level s, using Y = 0 in equation (9)."""
    return tuple((x, -x**3+3*x-2) for x in (1, -1))


def levels():
    values = critical_levels()
    require(discriminant() == multiply((-27,), multiply((0, 1), (4, 1))))
    for x, s in values:
        require(-3*x*x+3 == 0 and -12*x != 0)
        require(multiply(multiply((-x, 1), (-x, 1)), (2*x, 1))
                == (2+s, -3, 0, 1))
    require(multiply((0, 1), (-3, 0, 1)) == (0, -3, 0, 1))
    return values, discriminant()


def main():
    count, size, survivors = centralisers()
    print("Nonidentity permutations fixing a letter", count)
    print("Centraliser size for each nonzero translation", size)
    print("Commuting candidates for shifts 1 through 6", survivors)
    print("Bases, nonzero characters, killed pairs", basis_test())
    values, disc = levels()
    print("Critical X and level", values)
    print("Discriminant in ascending order", disc)


if __name__ == "__main__":
    main()
