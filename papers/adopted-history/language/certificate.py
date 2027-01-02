"""Audit all future fits from the 24 frozen affine rows. Standard library only.

Integer and rational arithmetic, except for correctly rounded Decimal.exp.
All bounds cover a closed box of radius 1e-6 around each stored entry.
"""
from fractions import Fraction as Q
from decimal import Decimal as D, localcontext, ROUND_CEILING
from pathlib import Path

ROOT = Path(__file__).resolve().parent
RAD = Q(1,10**6)
Q80 = Q(4,5)
EPS = 1-Q80


def exponential(x):
    """Upper bound exp(x) via upward argument rounding and next decimal."""
    with localcontext() as ctx:
        ctx.prec = 40
        ctx.rounding = ROUND_CEILING
        y = D(x.numerator)/D(x.denominator)
        return Q(y.exp().next_plus())


class Row:
    def __init__(self,line):
        self.d,self.b,*self.k = map(Q,line.split())
        assert len(self.k)==4 and min(self.k)>RAD

    def dot(self, coeff, upper=False):
        return sum(k*c + (RAD if upper else -RAD)*abs(c)
                   for k,c in zip(self.k,coeff,strict=True))

    def gap(self,z,coeff,other=False,upper=False):
        # z minus the opposite name or the log-sum-exp of all other tokens.
        d = (self.d if z else 0)-self.b if other else (2*z-1)*self.d
        return d + (2*RAD if upper else -2*RAD) + self.dot(coeff,upper)


def bounds(group,z,pair,other):
    gaps = [(row.gap(z,pair),row.gap(z,other,other=True)) for row in group]
    # Bounding the aggregate also bounds every single competing logit.
    prob = [1/(1+exponential(-2*a)+exponential(-2*b)) for a,b in gaps[:4]]
    # Round down for later work.
    return min(min(a,b) for a,b in gaps), [Q(int(p*10**10),10**10) for p in prob]


def start(z,r,match=False):
    a=Q(3+r+int(match),7+r)
    return bounds(E,z,[2*a-1]*4,[a]*4)


def carry(z, mass, label=-1):
    # label=-1 covers arbitrary corrections. +1 gives an agreeing hard label.
    c=[Q80*(2*x-1)+EPS*label for x in mass]
    return bounds(R,z,c,c)


def verify():
    # r=2 fails on the last query at removal, r=1 fails after one fit.
    d=E[-1].gap(1,[Q(1,9)]*4,upper=True)
    assert d<Q(-83,100)
    _,p=start(1,1)  # tied initial targets when the account conflicts
    # True Tim vs installed Lily. Use the same targets, so p bounds Tim.
    # Going from r=1 to r=0 raises Tim and lowers Lily.
    g,_=carry(1,p,1)
    assert g>Q(16,10)
    print("Counterexamples. Tim minus Lily at removal r=2 < -0.83, "
          "after correction r=1 > 1.6 in the reverse world.")
    for z in [0,1]:
        _,two=start(z,2)
        h,p=carry(z,two)
        assert h>Q(16,10) and min(p)>Q(97,100)
        h2,p2=carry(z,[Q(97,100)]*4)
        assert h2>3 and min(p2)>Q(999,1000)
        print(f"z={z} r>=2. First successor margin >1.6, mass >0.97, "
              "second margin >3, mass >0.999.")
        g,entry=start(z,3)
        assert g>Q(2,100) and min(entry)>Q(9,10)
        print(f"z={z} r>=3. Initial gap >0.02 and mass >0.90.")
        for m in (entry,[Q(999,1000)]*4):
            h,p=carry(z,m)
            assert h>Q(36,10) and min(p)>Q(999,1000)
            for match in [0,1]:
                y=2*match-1
                low=[Q80*(2*x-1)+EPS*y for x in m]
                high=[Q80+EPS*y]*4
                lo=min(row.gap(z,low) for row in R)
                hi=max(row.gap(z,high,upper=True) for row in R)
                cut=Q(73,10) if z else Q(8)
                if match:
                    assert lo>cut+Q(19,100)
                    # Normalized residual is at most twice the non-z mass.
                    _,pa=carry(z,m,1)
                    assert 2*(1-min(pa)) < Q(21,10**8)
                else:
                    assert hi<cut-Q(19,100)
                    # Each opposite name has P_w=P_z exp(-2*gap) in the relay.
                    top=max(row.gap(z,high,upper=True) for row in R[:4])
                    assert 2*min(p)/exponential(2*top) > Q(17,10**7)
        # A silent fit uses the whole sharpened probability vector.
        h,p=bounds(R,z,[Q(998,1000)]*4,[Q(998,1000)]*4)
        assert h>7 and min(p)>Q(999,1000)
        print(f"z={z}. Invariant, decoder margin >0.19 and silent fit verified.")
    print("After silence, agreement residual <2.1e-7, disagreement >1.7e-6.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rows=[Row(line) for line in (ROOT/"features.txt").read_text().splitlines()]
    assert len(rows)==24
    E,R=rows[:12],rows[12:]
    verify()
