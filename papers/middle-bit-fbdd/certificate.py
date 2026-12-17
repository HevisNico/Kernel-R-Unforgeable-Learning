"""Exact verifier for the finite cut lemma. Run python3 certificate.py.
Only the optional --generate step imports scipy and numpy.
Every linear expression is a constant followed by nine variable coefficients.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
import sys

FILE = Path(__file__).with_name("cuts.json")
BINS = [Q(t,8) for t in (0,1,2,3,4,8)]
BETA = Q(46,100)
ETA = Q(1,100000)
RATIO = Q(9165,10000)
THETA = [(1,8),(1,6),(1,5)]
VARS = "1 X r e f i j w g z".split()

class Lin(tuple):
    def __add__(self, x):
        if not isinstance(x,Lin):
            x = one*x
        return Lin(a+b for a,b in zip(self,x))
    __radd__=__add__
    def __neg__(self):
        return Lin(-a for a in self)
    def __sub__(self,x):
        return self+(-x)
    def __rsub__(self,x):
        return -self+x
    def __mul__(self,x):
        return Lin(a*x for a in self)
    __rmul__=__mul__
    def maximum(self):
        return self[0]+sum(max(x,0) for x in self[1:])

one,X,r,e,f,i,j,w,g,z = [Lin(Q(u==v) for u in VARS) for v in VARS]

def log_lower(num,den):
    # floor(100000 log2(num/den)), exact for num >= den.
    if num < den or den < 1:
        raise ValueError("invalid log ratio")
    return Q((num**100000//den**100000).bit_length()-1,100000)

SLOPES=[(log_lower(2*(v-u),v),log_lower(v-u,u)+Q(1,100000)) for u,v in THETA]

def systems(ratio=RATIO):
    # Coordinates are normalized by K. R lists expressions required to be >= 0.
    H = z
    Y = H-X
    T = H-Q(2,3)
    common = [H-Q(2,3), Y, Q(1,3)-r, i-w, j-g, X-j-w, Y-i-g,
              2*r-ratio+H-w-g, w+g-T]

    def tests(length,d,cap=None):
        # If cap is supplied it is at least max(length, r).
        rows = [r+ETA+d-BETA*(ratio-length)]
        if cap is not None:
            rows.extend(r+ETA+k*d-c*(ratio-cap) for c,k in SLOPES)
        return rows

    def ends(cap):
        return tests(i+j,X-j-w,cap)+tests(i+j,Y-i-g,cap)

    # Both w and g are at least T. Orient with an internal B run.
    # A may have an internal run as well.
    for internal in (0,1):
        U = f+internal*r
        V = e+r
        both = common+[w-T,g-T,e-i,f-j,e+f-r-T,X-U,Y-V]
        if not internal:
            both.append(j-f)
        both += tests(U,X-U,U if internal else None)+tests(V,Y-V,V)
        for large in (0,1):
            cap = i+j if large else r
            sign = 1 if large else -1
            yield f"both.{internal}.{large}", both+[sign*(i+j-r)]+ends(cap)

    # At least one end has length >= r. Orient with i >= r.
    # The terminal systems need no hypothesis on internal runs.
    base = common+[i-r,i+g-r-T]+ends(i+j)
    base += tests(j,X-j)+tests(i,Y-i,i)+tests(i+j-r,X-j-T+g)
    extra = {
        'B': [Y-i-r]+tests(i+r,Y-i-r,i+r),
        'A': [X-j-r]+tests(j+r,X-j-r,j+r),
        'terminal': [H-1],
    }
    for side,condition in extra.items():
        short = base+condition+[r-j,w-T]
        for k,(lo,hi) in enumerate(zip(BINS,BINS[1:])):
            # lo <= (i-r)/i <= hi, and g+w*(i-r)/i > T-1/K.
            yield f"short.{side}.{k}", short+[
                i-r-lo*i,hi*i-i+r,
                g+i-r-lo*(i-w)-T+ETA,g+hi*w-T+ETA]
        if side!='A':
            # When both ends are long we can orient with an internal B run.
            long = base+condition+[j-r,j+w-r-T]
            long += tests(j,X-j,j)+tests(i+j-r,Y-i-T+w)
            yield f"long.{side}",long


def discover(R):
    # Minimize the maximum over the box of a convex combination of rows.
    import numpy as np
    from scipy.optimize import linprog
    A=np.array(R,dtype=float)
    n,m=A.shape[0],A.shape[1]-1
    obj=np.r_[A[:,0],np.ones(m)]
    lp=linprog(obj,A_ub=np.c_[A[:,1:].T,-np.eye(m)],b_ub=np.zeros(m),
               A_eq=np.r_[np.ones(n),np.zeros(m)][None,:],b_eq=[1],method='highs')
    if not lp.success or lp.fun >= -1e-10:
        raise ArithmeticError(f"discovery failed {lp.message} {lp.fun}")
    return [[h,round(10**9*float(c))] for h,c in enumerate(lp.x[:n]) if c>1e-9]

def check(R,proof):
    total=0*one
    if not isinstance(proof,list):
        raise ValueError("expected list")
    for h,c in proof:
        if type(h)!=int or not 0<=h<len(R) or type(c)!=int or c<=0:
            raise ValueError("invalid multiplier or row number")
        total=total+c*R[h]
    # Even the maximum over the entire unit box must be strictly negative.
    if total.maximum()>=0:
        raise ArithmeticError("nonnegative maximum")
    return len(proof)

def check_parameters():
    if BINS[0]!=0 or BINS[-1]!=1 or any(l>=u for l,u in zip(BINS,BINS[1:])):
        raise ArithmeticError("incomplete ratio partition")
    if (RATIO-Q(2,3))/2 < Q(12,100):
        raise ArithmeticError("initial precision")
    if not RATIO < Q(9166,10000) < Q(11,12):
        raise ArithmeticError("no slack for rounding")


def diagnostic():
    # Separate from the cut proof. Change only the available length.
    ratio=Q(8,9)
    rows=dict(systems(ratio))["both.0.1"]
    H0=Q(72,100)
    t=Q(4,75)
    r0=Q(14,100)
    scores=[]
    for i0 in [r0,Q(115,1000)]:
        pt=[1,Q(2988,10000),r0,Q(1401,10000),t,i0,t,t,t,H0]
        if len(pt)!=len(VARS) or any(x<0 or x>1 for x in pt):
            raise ArithmeticError("diagnostic point")
        if any(sum(x*y for x,y in zip(row,pt))<0 for row in rows):
            raise ArithmeticError("three-quarter system")
        def score(length):
            return (ratio-H0+2*t)/2+BETA*length-t
        scores.append(score(i0))
    if not scores[0]>r0+ETA>scores[1] or score(t)>r0+ETA:
        raise ArithmeticError("extra test")
    print("Separate diagnostic at 8/9, both.0.1, scores",*(str(x) for x in scores))


def main():
    check_parameters()
    generate=sys.argv[1:]==["--generate"]
    if sys.argv[1:] and not generate:
        raise SystemExit("usage: python3 certificate.py [--generate]")
    data={} if generate else json.loads(FILE.read_text())
    seen=set()
    counts={"both":0,"short":0,"long":0}
    used=0
    for name,R in systems():
        if name in seen:
            raise ArithmeticError("repeated case")
        seen.add(name)
        if generate:
            try:
                data[name]=discover(R)
            except Exception:
                print("case",name)
                raise
        used+=check(R,data[name])
        counts[name.split('.')[0]]+=1
    if seen!=set(data):
        raise ArithmeticError("wrong coverage")
    if generate:
        FILE.write_text(json.dumps(data,sort_keys=True,indent=None).replace(']], "',']],\n"')+'\n')
    print("case counts",counts)
    print("verified",len(seen),"systems and",used,"positive integer multipliers")
    print("PASS using exact rational arithmetic")
    diagnostic()

if __name__=="__main__":
    main()
