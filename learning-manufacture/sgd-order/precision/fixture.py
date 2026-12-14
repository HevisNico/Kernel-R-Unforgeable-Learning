"""Dyadic data for logistic regression. No features depend on the hidden word.

A signed feature is u=y*x with x>0 and y in {-1,1}. All arithmetic here
constructs the public catalogue exactly. SGD is implemented in the checks.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt


@dataclass(frozen=True)
class Data:
    n: int
    k: int
    warm: tuple
    anchor: tuple
    pairs: tuple
    last: Q
    gain: tuple

    def order(self, word, *, remove):
        if not 0 <= word < 1 << self.n:
            raise ValueError("invalid word")
        out = [u for pair in self.warm for u in pair]
        out.extend(self.anchor[1:] if remove else self.anchor)
        for j, pair in enumerate(self.pairs):
            out.extend(pair[::-1] if word >> j & 1 else pair)
        out.append(self.last)
        out.extend(u for pair in self.gain for u in pair)
        return out


def catalogue(n, m=None):
    if n < 4:
        raise ValueError("expected at least four hidden pairs")
    k = (256*n-1).bit_length()
    if m is None:
        m = k-2
    if not 0 <= m <= k-2:
        raise ValueError("invalid number of gain steps")
    scale = 1 << k
    e = Q(1, scale)
    base = 1 + 2*e
    warm = [(1+(2*j+1)*e**4, -(1+(2*j+2)*e**4)) for j in range(8*k)]

    def item(j, sign, index):
        y = (-1)**j
        return y*base+sign*e+y*index*e**3

    anchor = (Q(-3, 4), item(0, 0, 1))
    pairs = tuple((item(j, +1, 2*j), item(j, -1, 2*j+1)) for j in range(1, n+1))
    last = item(n+1, 0, 2*n+2)
    root = isqrt(6*scale**8//4)
    gain = tuple((2*(root+2*i+1)*e**4, -2*(root+2*i+2)*e**4)
                 for i in range(m))
    data = Data(n, k, tuple(warm), anchor, pairs, last, gain)
    values = data.order(0, remove=False)
    assert len(set(map(abs, values))) == len(values) == 2*n + 16*k + 2*m + 3
    assert min(map(abs, values)) == Q(3, 4) and max(map(abs, values)) < Q(5, 2)
    assert all((u*scale**4).denominator == 1 for u in values)
    return data
