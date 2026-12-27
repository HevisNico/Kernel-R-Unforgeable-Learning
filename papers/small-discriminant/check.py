"""Exact numerical checks for How small can the discriminant be?

>>> example(4, 3)
(20, 101)
>>> example(3, 5)
(21, 190)
>>> flag_sum(4, 5)
15
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial


def require(condition):
    if not condition:
        raise ArithmeticError("identity failed")


def example(n, k):
    """Rank and discriminant for evaluation on a projective hyperplane."""
    r = comb(k + n - 1, n - 1)
    # ch(E) = r - exp(kH) + exp((k-1)H)
    twice_ch2 = (k - 1)**2 - k**2
    delta = 1 - r * twice_ch2
    require(delta == 2*r*k - (r - 1))
    require(k**(n-1) <= r * factorial(n-1) <= (k+n-1)**(n-1))
    return r, delta


def variance(ranks, degrees, normal, costs):
    """Use intersection form diag(1,-1) and H=(1,0) in (3) and (6)."""
    r = sum(ranks)
    d, e = sum(degrees), sum(normal)
    pairs = list(zip(ranks, degrees, normal, costs))
    twice_ch2 = sum(Q(x*x-y*y, a) - c for a, x, y, c in pairs)
    D = Q(d*d-e*e, r) - twice_ch2
    V = sum(a * (Q(x, a) - Q(d, r))**2 for a, x, _, _ in pairs)
    norm = sum(a * ((Q(x, a)-Q(d, r))**2 + (Q(y, a)-Q(e, r))**2)
               for a, x, y, _ in pairs)
    pairwise = sum(a*b*(Q(x, a)-Q(z, b))**2
                   for i, (a, x, _, _) in enumerate(pairs)
                   for b, z, _, _ in pairs[:i])
    require(pairwise == r*V)
    require(D + 2*V == sum(costs) + norm)
    require(D + V >= sum(costs))
    return D + 2*V


def flag_sum(n, length):
    """Count nested choices when the surface tail is one through length."""
    require(n >= 3 and length >= 1)
    row = [1] * length
    for _ in range(n-2):
        row = [sum(row[j:]) for j in range(length)]
    total = sum(comb(t+n-4, n-3) for t in range(1, length+1))
    require(row[0] == total == comb(length+n-3, n-2))
    return total


def main():
    count = 0
    for n, k in product(range(2, 10), range(1, 101)):
        example(n, k)
        count += 1
    print("Hyperplane examples:", count)
    for n in range(2, 6):
        print(f"Dimension {n}, k=10, rank and discriminant:", *example(n, 10))
    count = 0
    for ranks in product((1, 2, 5), repeat=3):
        for ds in product(range(-2, 3), repeat=3):
            variance(ranks, ds, (2, -3, 1), (0, 3, 7))
            count += 1
    print("Variance and norm identities:", count)
    for n in range(3, 11):
        for length in range(1, 51):
            flag_sum(n, length)
    print("Flag sums:", 8 * 50)
    # The least forced pairing rank for two coordinate subspaces is exact.
    count = 0
    for m in range(1, 51):
        for a, b in product(range(m+1), repeat=2):
            left, right = set(range(a, m)), set(range(m-b))
            require(len(left & right) == max(m-a-b, 0))
            count += 1
    print("Pairing boundary cases:", count)


if __name__ == "__main__":
    main()
