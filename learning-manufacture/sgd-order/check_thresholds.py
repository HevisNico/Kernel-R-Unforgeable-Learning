"""Exact rational interval certificate for the one-step collisions.

No floating-point evaluation is used in the assertions. All exp arguments
are in [0, 2]. The Taylor tail is bounded by a geometric series.
"""

from dataclasses import dataclass
from fractions import Fraction as Q


@dataclass(frozen=True)
class Box:
    lo: Q
    hi: Q

    def __post_init__(self):
        if not (isinstance(self.lo, Q) and isinstance(self.hi, Q) and self.lo <= self.hi):
            raise ValueError("invalid rational enclosure")

    def __add__(self, value):
        b = as_box(value)
        return Box(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, value):
        return self + (-as_box(value))

    def __rsub__(self, value):
        return as_box(value) - self

    def __mul__(self, value):
        b = as_box(value)
        products = [x*y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Box(min(products), max(products))

    __rmul__ = __mul__

    def reciprocal(self):
        if self.lo <= 0:
            raise ValueError("expected positive interval")
        return Box(1/self.hi, 1/self.lo)


def as_box(x):
    return x if isinstance(x, Box) else Box(Q(x), Q(x))


def exp_point(x):
    assert Q(0) <= x <= 2
    n = 14
    total = term = Q(1)
    for k in range(1, n+1):
        term *= x/k
        total += term
    first = term*x/(n+1)
    return Box(total, total + first/(1-x/(n+2)))


def tanh(x):
    # Monotonicity avoids interval division by an overlapping range.
    a = exp_point(2*x.lo).lo
    b = exp_point(2*x.hi).hi
    return Box((a-1)/(a+1), (b-1)/(b+1))


def gap_and_slope(sign, rate):
    rplus = (1+exp_point(Q(1, 2))).reciprocal()
    r = rplus if sign == 1 else 1-rplus
    h = tanh(Q(3, 4)*rate*r)
    gap = 2*rate*r + (1+sign*rate*r)*h
    slope = 2*r + sign*r*h + (1+sign*rate*r)*Q(3, 4)*r*(1-h*h)
    return gap, slope


def check(name, value, lower, upper):
    assert Q(lower) < value.lo <= value.hi < Q(upper)
    print(lower, "<", name, "<", upper)


def main():
    span = Box(Q(9, 5), Q(2))
    for endpoint, low, high in ((span.lo, "-0.011", "-0.010"),
                                (span.hi, "0.099", "0.100")):
        rate = as_box(endpoint)
        plus, _ = gap_and_slope(1, rate)
        minus, _ = gap_and_slope(-1, rate)
        check(f"g+({endpoint}) - g-({endpoint})", plus-minus, low, high)
    _, a = gap_and_slope(1, span)
    _, b = gap_and_slope(-1, span)
    check("g+' on [9/5, 2]", a, "1.25", "1.4")
    check("g-' on [9/5, 2]", b, "0.6", "0.85")
    check("reflected-pair determinant on the diagonal", b*b-a*a, "-1.6", "-0.8")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
