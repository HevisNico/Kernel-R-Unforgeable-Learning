"""Finite audit of the silent-iteration inequalities. Python standard library.

Run from any directory. The default input is ../features.txt relative to this
script. A sole optional argument may specify the same feature file elsewhere.
Each affine coefficient has an independent absolute uncertainty of 0.000001.
All arithmetic is rational apart from one outward exponential bound.
"""
from decimal import Decimal as D, localcontext, ROUND_CEILING
from fractions import Fraction as Q
from pathlib import Path
import sys

RAD = Q("0.000001")
N = 4
A = Q("0.82")
B = Q("0.9999")
Q80 = Q("0.8")
UNIFORM = Q(1, 511)


def exphi(x):
    """Argument rounded up, exp correctly rounded, then one decimal up."""
    with localcontext() as ctx:
        ctx.prec = 40
        ctx.rounding = ROUND_CEILING
        return Q((D(x.numerator) / D(x.denominator)).exp().next_plus())


def target_gap(mass):
    return mass - (1-mass)*UNIFORM


def vector(x):
    return x if isinstance(x, list) else [x]*N


class Row:
    def __init__(self, line):
        self.d, self.b, *self.k = map(Q, line.split())
        assert len(self.k) == N and min(self.k) > RAD

    def dot(self, x, direction):
        return sum(k*c + direction*RAD*abs(c)
                   for k, c in zip(self.k, vector(x), strict=True))

    def tail(self, z, pair, others, upper):
        """Tail = total nonwinner mass. Inputs bound target gaps against
        the other name and all remaining tokens, respectively. Lower gaps
        give an upper tail and upper gaps give a lower tail."""
        sign = -1 if upper else 1
        g = (2*z-1)*self.d + sign*2*RAD + self.dot(pair, sign)
        h = z*self.d - self.b + sign*2*RAD + self.dot(others, sign)
        odds = (exphi(-2*g) + exphi(-2*h) if upper
                else 1/exphi(2*g) + 1/exphi(2*h))
        value = odds/(1+odds)
        scale = 10**17
        return Q(int(value*scale) + int(upper), scale)


def inverse_check(rows):
    # Exact inverse of the central 4 by 4 Gram matrix.
    a = [r.k[:] + [Q(i == j) for j in range(N)] for i,r in enumerate(rows)]
    for j in range(N):
        pivot = a[j][j]
        assert pivot > 0
        a[j] = [v/pivot for v in a[j]]
        for i in range(N):
            if i != j:
                a[i] = [v-a[i][j]*w for v,w in zip(a[i],a[j],strict=True)]
    norm = max(sum(map(abs,r[N:])) for r in a)
    assert norm < 169 and norm*N*RAD < 1
    assert norm/(1-norm*N*RAD) < 169
    print("Transfer inverse infinity norm < 169 throughout the box.")


def verify(E, R):
    inverse_check(R)
    for row in R:
        assert row.dot(1,-1) > 10 and row.dot(1,1) < Q("10.27")
    low = Q("4e-9")
    high = Q("3.30e-8")
    assert 20*(1-high)*low > Q("7.9e-8")
    assert 4*Q("10.27")*high < Q("1.36e-6")
    # The same-depth comparison needs no candidate correction in either
    # reference. Spread the complement of the winner over all other tokens.
    r = target_gap(A)
    s = target_gap(B)
    assert Q("0.84")-r > Q("0.019") and r-Q("0.80") > Q("0.019")
    assert Q("0.999")/exphi(-Q("0.38")) > Q("1.45")
    assert (1-1/Q("1.45"))*Q("1.57e-7") > Q("4e-8")
    for z in (0,1):
        for row in R:
            assert row.tail(z,1,1,False) > low
            assert row.tail(z,Q("0.998"),Q("0.998"),True) < high
            assert row.tail(z,r,r,False) > Q("1.57e-7")
            assert row.tail(z,r,r,True) < Q("0.001")
            assert row.tail(z,s,s,True) < high

        # Three source votes and one correction. For agreeing truth compute
        # lower and upper nonwinner masses in the mixed target before C0.
        b = [Q80*row.tail(z,Q("0.4"),Q("0.7"),False) for row in E]
        b_upper = [Q80*row.tail(z,Q("0.4"),Q("0.7"),True) for row in E]
        # For disagreeing truth first upper-bound the source tail, then the
        # nonwinner masses d of D0, using the true rival for the hard label.
        wrong = [row.tail(z,Q("0.2"),Q("0.6"),True) for row in E]
        assert max(wrong) < Q("0.1") and max(b_upper) < Q("0.08")
        other = [Q80*(1-2*v) for v in wrong]
        pair = [v-Q("0.2") for v in other]
        d = [row.tail(z,pair,other,True) for row in R]
        assert max(d) < Q("0.001")
        for row in R:
            assert row.tail(z,[1-2*v for v in b_upper],
                            [1-2*v for v in b_upper],True) < Q("1e-6")
            # In each comparison the smaller of the two log-odds
            # differences is twice a lower bound on a logit gap difference.
            assert row.dot([s-(1-v) for v in b],-1) > Q("0.0007")
            assert row.dot([1-2*v-s for v in d],-1) > Q("0.00013")
        assert (1-Q("1e-6"))/exphi(-Q("0.00026")) > Q("1.00025")
        print(f"z={z}. Strict interleaving at entry, all four transfer rows.")
    print("Ordered lower gain > 7.9e-8. Uniform contraction factor < 1.36e-6.")
    print("Initial same-depth winner separation > 4e-8.")
    print("Silent nonwinner mass per transfer row in (4e-9,3.30e-8).")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    default = Path(__file__).resolve().parent.parent/"features.txt"
    path = Path(sys.argv[1]) if len(sys.argv)>1 else default
    lines = path.read_text().splitlines()
    assert len(lines)==24
    verify([Row(l) for l in lines[:4]], [Row(l) for l in lines[12:16]])
