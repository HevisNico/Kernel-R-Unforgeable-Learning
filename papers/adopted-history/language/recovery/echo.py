"""Interval certificate for winner recovery and the uniform rounding threshold.

Standard library only. Run python3 -I -B echo.py. See bounds.md.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import certificate as c

G = 1_000_000
LO, HI = 200_000, 5_000_000
HALF = Q(1,2)


def ordinary_confidence(z, ordinary):
    # Extra column logsumexp of ordinary rival baselines relative to Lily.
    # This proves saturation for unsharpened probabilities, all 12 positions.
    coeff = [Q(998,1000)]*4
    for row,h in zip(c.R,ordinary,strict=True):
        pair = row.gap(z,coeff)
        other = (row.d if z else 0)-h-2*c.RAD+row.dot(coeff)
        prob = 1/(1+c.exponential(-pair)+c.exponential(-other))
        assert prob>Q(998,1000)


def agreement(z,m,gain,rounded):
    _,p = c.carry(z,m,1)
    # After nearest-grid rounding and normalization, non-z mass at most doubles.
    factor = 4 if rounded else 2
    coeff = [1-factor*gain*(1-x) for x in p]
    return min(row.gap(z,coeff,other=o) for row in c.R for o in (False,True))


def disagreement(z,m,gain):
    _,p = c.carry(z,m)
    high = [c.Q80-c.EPS]*4
    w_other = [c.EPS-c.Q80*(1-x) for x in m]
    diff, opposite = [],[]
    for j,row in enumerate(c.R[:4]):
        b = row.gap(1-z,w_other,other=True)
        a = row.gap(z,high,upper=True)
        assert b>0
        pw = p[j]/c.exponential(2*a)
        diff.append(pw*(1-c.exponential(-2*b)))
        opposite.append(pw)
    return min(min(row.gap(1-z,[2*gain*x-1 for x in opposite]),
                   row.gap(1-z,[gain*x for x in diff],other=True)) for row in c.R)


def grid_threshold(z,r):
    # r=4 stands for ALL r>=4; entry mass is bounded by the value at four.
    _,m = c.start(z,r)
    q = Q(3+r,7+r)
    lower_w = [Q(0)]*4
    if r==3:
        for i,row in enumerate(c.E[:4]):
            d = row.gap(z,[2*q-1]*4,upper=True)
            lower_w[i] = m[i]/c.exponential(2*d)
    others = [c.Q80*(2*x-1) for x in m]
    low = [x-c.EPS for x in others]
    high = [c.Q80*(1-2*x)-c.EPS for x in lower_w]
    _,mass = c.bounds(c.R,z,low,others)
    bits = 13+3*z+(r-3)
    prev = HALF/(2**(bits-1)-1)
    # Sharpened mass of any non-z token below the old half-grid in both worlds.
    assert 1-min(c.carry(z,m,1)[1]) < prev
    for row in c.R[:4]:
        assert c.exponential(-2*row.gap(z,low)) < prev
        assert c.exponential(-2*row.gap(z,others,other=True)) < prev
        assert row.gap(1-z,[c.EPS-c.Q80*(1-u) for u in m],other=True)>0
    j=1+z
    row=c.R[j]
    # One witness relay where the opposite name clears the next half-grid.
    delta = Q(1,2**bits-1)
    L = mass[j]/c.exponential(2*row.gap(z,high,upper=True))
    U = c.exponential(-2*row.gap(z,others,other=True))
    assert L>delta/2 and L>5*U
    # Works for all finer grids as well, even after normalizing the rounded row.
    diff = (L-U)/2/(1+256*delta)
    k = [diff if i==j else Q(0) for i in range(4)]
    assert min(row.gap(1-z,[2*G*x-1 for x in k]) for row in c.R)>Q(27,10)
    assert min(row.gap(1-z,[G*x for x in k],other=True) for row in c.R)>Q(27,10)
    assert agreement(z,m,G,True)>Q(27,10)
    print("Z",z,"copies",("3" if r==3 else ">=4"),"first bits",bits,
          "relay",j+1,"L >",int(L*10**10),"U <",int(U*10**10)+1,"in 1e-10 units")


def verify():
    rows=[c.Row(s) for s in (HERE.parent/"features.txt").read_text().splitlines()]
    assert len(rows)==24
    c.E,c.R=rows[:12],rows[12:]
    ordinary=[Q(s) for s in (HERE/"ordinary.txt").read_text().splitlines()]
    for z in range(2):
        initial,entry=c.start(z,3)
        assert initial>0
        invariant=[Q(999,1000)]*4
        for m in (entry,invariant):
            margin,p=c.carry(z,m)
            assert margin>0 and min(p)>Q(99966,100000)
            # The rounded non-z mass then remains below 0.001.
            assert 2*(1-min(p))<Q(1,1000)
            assert disagreement(z,m,LO)>Q(22,10)
            assert agreement(z,m,HI,False)>Q(22,10)
            assert min(agreement(z,m,G,False),disagreement(z,m,G))>Q(704,100)
        ordinary_confidence(z,ordinary)
        for r in (3,4):
            grid_threshold(z,r)
    print("Ordinary silent winner probability >0.998 on all 12 prompts.")
    print("Recovered margin >2.2 at gains 200000 through 5000000, >7.04 at 1000000.")
    print("After rounding from the first correction, margin >2.7 at and above each precision cut.")
    print("After rounding below each cut, every transmitted row equals the same one-hot vector.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    verify()
