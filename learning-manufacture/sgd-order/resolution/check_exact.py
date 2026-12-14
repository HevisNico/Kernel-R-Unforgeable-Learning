"""Exact finite checks of epoch schedules and the critical-rate obstruction."""

from fractions import Fraction as Q
from itertools import permutations, product
from math import isqrt


def profiles(n):
    """Width two, with a final singleton if n is odd."""
    return sorted({tuple(tuple(sorted(p[i:i+2])) for i in range(0, n, 2))
                   for p in permutations(range(n))})


def subset_sums(weights):
    return {sum(a*b for a, b in zip(weights, bits, strict=True))
            for bits in product(range(2), repeat=len(weights))}


def moments(history, weights, n):
    # A full pair contributes weight once per member and a singleton twice.
    # This clears denominators of the first and second moments simultaneously.
    mass = [0]*n
    before = [0]*(n*n)
    for epoch, weight in zip(history, weights, strict=True):
        for batch in epoch:
            w = weight*2//len(batch)
            for i, seen in enumerate(mass):
                for j in batch:
                    before[i*n+j] += seen*w
            for j in batch:
                mass[j] += w
    return tuple(mass), tuple(before)


def check_moments():
    print("records weights histories masses joint_moments distinct_squared_sums")
    for n in (4, 5):
        catalogue = profiles(n)
        for weights in ((1, 1, 1), (3, 4, 5), (1, 2, 3), (4, 6, 9), (100, 90, 81)):
            seen = {moments(h, weights, n) for h in product(catalogue, repeat=3)}
            count = len(catalogue)**3
            sq = len(subset_sums(tuple(w*w for w in weights)))
            assert (len(seen) == count) == (sq == 8)
            print(n, weights, count, len({c for c, _ in seen}), len(seen), sq)


# The zero-parameter tanh witness reduces to a scalar logit difference.
# z -> z + s*(d-tanh(z/2)), where d = twice the batch label mean minus one.
A = (1, 0, -1)
B = (0, 1, -1)
S = 2**192


def series(word, degree):
    """Truncate the scalar SGD run with rational arithmetic.

    Compute t = tanh(z/2) from t' = (1-t^2) z'/2, with z(0) = t(0) = 0.
    """
    z = [Q(0)]*(degree+1)
    for epoch in word:
        for d in epoch:
            t = [Q(0)]*degree
            g = [Q(1)]
            for j in range(1, degree):
                t[j] = sum(i*z[i]*g[j-i] for i in range(1, j+1))/(2*j)
                g.append(-sum((t[i]*t[j-i] for i in range(1, j)), Q(0)))
            z[1] += d
            for j in range(2, degree+1):
                z[j] -= t[j-1]
    return z


def check_cancellation():
    print("constant_rate_epochs first_differing_power logit_coefficient")
    left, right = [A], [B]
    for h in range(7):
        x = series(left, h+2)
        y = series(right, h+2)
        expected = -Q(1, 2)*Q(-3, 2)**h*2**(h*(h-1)//2)
        assert x[:-1] == y[:-1] and x[-1]-y[-1] == expected
        print(len(left), h+2, expected)
        left, right = left+right, right+left


def scalar_step(span, rate, d):
    """Enclose the map in integers at scale S.

    The update is increasing in z for 0 < s < 2 and affine in s at fixed z.
    Integrating tanh^2(t) <= t^2 gives |tanh(z/2)-z/2| <= |z|^3/24.
    """
    assert 0 < rate[0] <= rate[1] < 2*S
    denominator = 24*S**3
    lo, hi = span
    low = d*denominator-12*lo*S*S-abs(lo)**3
    high = d*denominator-12*hi*S*S+abs(hi)**3
    left = lo+min(s*low for s in rate)//denominator
    right = hi-min(-s*high for s in rate)//denominator
    assert left <= right
    return left, right


def contrast(epochs, power):
    """The first word is A then all B. The second is B then all A."""
    x = y = (0, 0)
    for j in range(1, epochs+1):
        # s_j = 2^(power-epochs) * 2^(-j/2).
        exponent = 2*(192+power-epochs)-j
        assert exponent >= 0
        lower = isqrt(1 << exponent)
        rate = lower, lower+1
        for a, b in zip(A, B, strict=True):
            x = scalar_step(x, rate, a if j == 1 else b)
            y = scalar_step(y, rate, b if j == 1 else a)
    return x[0]-y[1], x[1]-y[0]


def check_critical():
    print("epochs negative_upper positive_lower (integers in units of 2^-192)")
    for epochs in (8, 12, 16, 24, 32, 48, 56):
        negative = contrast(epochs, -4)[1]
        positive = contrast(epochs, 4)[0]
        assert negative < 0 < positive
        print(epochs, negative, positive)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_moments()
    check_cancellation()
    check_critical()
