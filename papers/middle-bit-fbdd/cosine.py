"""Rigorous upper bounds for the transfer operator in the cosine test."""
from fractions import Fraction as Q
from math import factorial

CELLS = 2048
UNIT = 10**12
PI_LOW = Q(314159, 100000)


def verify_pi():
    # Machin's identity. Four alternating terms give a lower bound at 1/5,
    # and the first term gives an upper bound at 1/239.
    lower = sum(Q((-1)**k, (2*k+1)*5**(2*k+1)) for k in range(4))
    if 16*lower - Q(4,239) <= PI_LOW:
        raise ArithmeticError("pi bound")


def upper_cos(j):
    # cos(pi t / 2) is decreasing. Evaluate at the left endpoint with
    # a lower bound on pi and truncate at the positive degree-12 term.
    x = PI_LOW*j/(2*CELLS)
    upper = sum((-1)**k * x**(2*k) / factorial(2*k) for k in range(7))
    return (upper*UNIT).__ceil__()


def verify(upper, floor, exponent, loss):
    if (1/floor)**loss.denominator > 2**loss.numerator:
        raise ArithmeticError("deletion factor")
    coeff = [max(u, int(UNIT*floor)) for u in upper]
    if int(UNIT*floor) != UNIT*floor:
        raise ArithmeticError("floor must be represented exactly")

    def apply(v):
        # The two images of cell j lie in cells j//2 and (j+CELLS)//2.
        return [coeff[j]*v[j//2] + coeff[-1-j]*v[(j+CELLS)//2]
                for j in range(CELLS)]

    # Any positive vector that passes the final inequalities is sufficient.
    v = [UNIT]*CELLS
    for _ in range(24):
        raw = apply(v)
        m = max(raw)
        v = [k*UNIT//m for k in raw]
    if min(v) <= 0:
        raise ArithmeticError("nonpositive test vector")
    ratio = max(Q(a, 2*UNIT*b) for a,b in zip(apply(v),v))
    if ratio**exponent.denominator * 2**exponent.numerator >= 1:
        raise ArithmeticError(f"inadequate contraction at {floor}, ratio {ratio}")
    print(f"PASS floor {floor}, decay {exponent}, loss {loss}, {CELLS} cells")


if __name__ == "__main__":
    verify_pi()
    upper = [upper_cos(j) for j in range(CELLS)]
    verify(upper, Q(2,5), Q(53,100), Q(1323,1000))
    verify(upper, Q(1,2), Q(46,100), Q(1))
