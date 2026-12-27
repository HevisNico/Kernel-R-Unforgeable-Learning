"""Finite checks for the three-dimensional branches. Standard library only.

>>> costs(2), costs(3)
(1806336, 91969053696)
>>> reduction()
(-3, 0, 0, 0, 0)
>>> degree_count(2)
210
"""
from itertools import combinations_with_replacement, product
from math import comb, gcd, prod


def require(condition):
    if not condition:
        raise ArithmeticError("check failed")


def local_test(p, last):
    """Test (3) for every nonzero x and c, using the first few witnesses."""
    weights = (1, 1, 1, last)
    vectors = list(product(range(p), repeat=4))[1:]
    by_square = [[] for _ in range(p)]
    for a in vectors:
        dual = tuple(t * u % p for t, u in zip(a, weights))
        by_square[sum(t * u for t, u in zip(a, dual)) % p].append(dual)
    for c, duals in enumerate(by_square):
        for x in vectors:
            require(any((sum(t * u for t, u in zip(x, y)) - c) % p
                        for y in duals))
    return len(vectors) * p, len(by_square[0])


def degree_count(d):
    return comb(19 + d, 19)


def rank(rows, p):
    pivots = {}
    for row in rows:
        for i, x in enumerate(row):
            if not x:
                continue
            if i not in pivots:
                inv = pow(x, -1, p)
                pivots[i] = [v * inv % p for v in row]
                break
            row = [(u - x * v) % p for u, v in zip(row, pivots[i])]
    return len(pivots)


def evaluations(d, indices, p=1000000007):
    """Evaluate the actual translated monomials with first coordinate 1/2."""
    bases = []
    n = 1
    while len(bases) < 19:
        c = 1 + 42 * n
        if all(gcd(c, a) == 1 for a in bases):
            bases.append(c)
        n += 1
    monomials = list(combinations_with_replacement(range(20), d))
    require(len(monomials) == degree_count(d))
    raw = [1] + bases
    require(len({prod(raw[j] for j in m) for m in monomials}) == len(monomials))
    rows = []
    for i in indices:
        v = [pow(2, -1, p)] + [pow(c, i, p) - 1 for c in bases]
        rows.append([prod(v[j] for j in m) % p for m in monomials])
    return rank(rows, p)


def costs(k):
    return prod((k**2 - k**j)**2 for j in (3, 4, 5))


def reduction():
    terms = [(-4, 1), (7, 10), (-7, 12), (4, 21), (-3, 22)]
    return tuple(sum(a * comb(b, i) for a, b in terms) for i in range(5))


def generation_bound():
    """Residual masses and first moments from Theorem 8.

    >>> generation_bound()
    (240, 5130, 150, 3330)
    """
    def weight(i):
        return (i - 10) * (i - 11)

    mass = sum(weight(i) for i in range(20)) - 4 * weight(0)
    moment = sum(i * weight(i) for i in range(20))
    rest = mass - weight(20)
    first = moment - 20 * weight(20)
    require(weight(23) > rest and first > 22 * rest)
    require(moment > 19 * mass)
    return mass, moment, rest, first


def main():
    for prime in (5, 7, 11):
        nonsquare = next(t for t in range(2, prime)
                         if pow(t, (prime - 1) // 2, prime) != 1)
        for last in (1, nonsquare):
            total, isotropic = local_test(prime, last)
            print(f"p={prime}, last={last}: {total} pairs, "
                  f"{isotropic} nonzero isotropic vectors")
    for d in (1, 2):
        size = degree_count(d)
        ranks = [evaluations(d, seq) for seq in (
            range(1, size + 1), range(7, 7 + 3 * size, 3),
            [i*i + 1 for i in range(size)])]
        require(ranks == [size] * 3)
        print(f"Degree {d} ranks:", *ranks)
    for a, b in product(range(1, 129), repeat=2):
        require(gcd(a**3, b**3) == gcd(a, b)**3)
    print("GCD identities:", 128**2)
    require(12 * (4 - 8) * (4 - 16) == 576)
    require(reduction() == (-3, 0, 0, 0, 0))
    print("Central factor:", 576)
    print("Jet factors:", costs(2), costs(3))
    print("Rank polynomial at 1:", *reduction())
    print("Generation bound:", *generation_bound())


if __name__ == "__main__":
    main()
