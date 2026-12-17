"""Directed rational checks for every transfer estimate in the paper."""
from fractions import Fraction as Q
from math import factorial, isqrt

CELLS = 8192
UNIT = 10**12
PI_LOW, PI_HIGH = Q(314159,100000), Q(314160,100000)


def verify_pi():
    def atan_terms(b,n):
        return sum(Q((-1)**k, (2*k+1)*b**(2*k+1)) for k in range(n))
    if (16*atan_terms(5,4)-4*atan_terms(239,1) <= PI_LOW or
        16*atan_terms(5,5)-4*atan_terms(239,2) >= PI_HIGH):
        raise ArithmeticError("pi enclosure")


def coefficients():
    # Bound cos(pi t/2) for t in cell j by its two endpoint bounds.
    # The lower polynomial may become negative at the right boundary.
    def poly(t,n):
        return sum((-1)**k * t**(2*k) / factorial(2*k) for k in range(n))
    hi = [(poly(PI_LOW*j/(2*CELLS),7)*UNIT).__ceil__() for j in range(CELLS)]
    lo = [max(0,(poly(PI_HIGH*(j+1)/(2*CELLS),6)*UNIT).__floor__())
          for j in range(CELLS)]
    return lo,hi


def add_images(coeff,v):
    return [coeff[j]*v[j//2] + coeff[-1-j]*v[(j+CELLS)//2]
            for j in range(CELLS)]


def check_ratio(ratio,exponent,label):
    if ratio**exponent.denominator * 2**exponent.numerator >= 1:
        raise ArithmeticError(f"inadequate contraction at {label}")
    print(f"PASS {label}, exponent {exponent}, {CELLS} cells")


def certify(coeff,exponent,label):
    # Only the final vector inequalities enter the certificate.
    v = [UNIT]*CELLS
    for _ in range(32):
        raw = add_images(coeff,v)
        m = max(raw)
        v = [k*UNIT//m for k in raw]
    if min(v) <= 0:
        raise ArithmeticError("nonpositive test vector")
    ratio = max(Q(a,2*UNIT*b) for a,b in zip(add_images(coeff,v),v))
    check_ratio(ratio,exponent,label)


def end_test(hi,c,decay,loss):
    if (1/c)**loss.denominator > 2**loss.numerator:
        raise ArithmeticError("deletion factor")
    coeff = [max(u,(UNIT*c).__ceil__()) for u in hi]
    certify(coeff,decay,f"floor {c}, loss {loss}")


def middle_test(hi,power,decay):
    cap = isqrt(UNIT**2//2)+1
    coeff = [Q(max(x,cap)**power, UNIT**(power-1)).__ceil__() for x in hi]
    certify(coeff,power*decay,f"floor 1/sqrt(2), power {power}")


def adjacency(lo,hi):
    # Upper bound T^2 1 / T 1 for the unclipped power 3/2.
    up = [isqrt(x**3//UNIT)+1 for x in hi]
    down = [isqrt(x**3//UNIT) for x in lo]
    first_up = [x+y for x,y in zip(up,reversed(up))]
    first_lo = [x+y for x,y in zip(down,reversed(down))]
    if min(first_lo) <= 0:
        raise ArithmeticError("nonpositive denominator")
    second_up = add_images(up,first_up)
    ratio = max(Q(a,2*UNIT*b) for a,b in zip(second_up,first_lo))
    check_ratio(ratio,Q(3,2)*(Q(1,2)+Q(53,1000)),"adjacent matches")


if __name__ == "__main__":
    verify_pi()
    lo,hi = coefficients()
    end_test(hi,Q(2,5),Q(53,100),Q(1323,1000))
    end_test(hi,Q(1,2),Q(46,100),Q(1))
    end_test(hi,Q(7,10),Q(3145,10000),Q(515,1000))
    end_test(hi,Q(9,10),Q(12,100),Q(153,1000))
    middle_test(hi,2,Q(283,1000))
    middle_test(hi,3,Q(2525,10000))
    adjacency(lo,hi)
