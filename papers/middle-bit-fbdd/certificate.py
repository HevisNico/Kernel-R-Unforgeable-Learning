"""Exact verifier for the finite cut lemma. Run python3 certificate.py.
Only the optional --generate step imports scipy and numpy.
Every linear expression is a constant followed by ten variable coefficients.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
import sys

FILE = Path(__file__).with_name("cuts.json")
BINS = [Q(t,8) for t in (0,1,2,3,4,8)]
BETA = Q(46,100)
ETA = Q(1,1000000)
RATIO = Q(8888,10000)
PAD = Q(3,40)
ENDS = [(Q(3145,10000),Q(515,1000)),(Q(120,1000),Q(153,1000))]
MIDDLE = [(Q(2525,10000),Q(53,1000)),(Q(283,1000),Q(0))]
THETA = [(1,6)]
VARS = "1 X r e f i j w g a z".split()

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

one,X,r,e,f,i,j,w,g,a,z = [Lin(Q(u==v) for u in VARS) for v in VARS]

def log_lower(num,den):
    # floor(100000 log2(num/den)), exact for num >= den.
    if num < den or den < 1:
        raise ValueError("invalid log ratio")
    return Q((num**100000//den**100000).bit_length()-1,100000)

def slopes(angles):
    return [(log_lower(2*(v-u),v),log_lower(v-u,u)+Q(1,100000)) for u,v in angles]

SLOPES=slopes(THETA)
JOINT_LOW=slopes([(9,100)])
JOINT_HIGH=slopes([(7,20),(2,5)])

def systems(ratio=RATIO):
    # Coordinates are normalized by K. R lists expressions required to be >= 0.
    H = z
    Y = H-X
    T = H-Q(2,3)
    common = [H-Q(2,3), Y, Q(1,3)-r, i-w, j-g, X-j-w, Y-i-g,
              2*r-ratio+H-w-g, w+g-T]

    def tests(length,d,cap=None):
        # If cap is supplied it is at least max(length, r).
        rows = [r+ETA+d-BETA*(ratio-length),
                r+ETA+Q(1323,1000)*d-Q(53,100)*(ratio-length)]
        if cap is not None:
            rows.extend(r+ETA+k*d-c*(ratio-cap) for c,k in SLOPES)
        return rows

    def ends(cap):
        return tests(i+j,X-j-w,cap)+tests(i+j,Y-i-g,cap)

    def interior(key, rows, side, length, single):
        # Reflect in the A case. In these coordinates B has the internal run.
        if side=='terminal':
            yield key,rows
            return
        I,J,W,G,v = (j,i,g,w,X) if side=='A' else (i,j,w,g,Y)
        C = length-I-a
        full = length+J-a
        d = v-length-G+a
        more = rows+[G-a,C,d]
        if single:
            more.append(G+W-a-T)
        m = ratio-H+W+G
        adjacent = 2*m-(ratio-I-J-C)
        for beta,k in ENDS:
            for beta2,k2 in ENDS:
                for gamma,delta in MIDDLE:
                    if beta+beta2+delta <= Q(1,2):
                        gain = (m*Q(1,2)+delta*adjacent+gamma*C
                                +beta*I-k*W+beta2*(J-a)-k2*(G-a))
                        more.append(r+ETA-gain)
        # a=0, or the full union contains all of [0,r).
        yield key+".zero",more+[-a]
        joint = []
        for u,v1 in JOINT_LOW:
            for u2,v2 in JOINT_HIGH:
                joint.append(r+ETA-u*(ratio-full)+v1*d-u2*I+v2*W)
        yield key+".hit",more+joint

    # Both end counts are large. Orient with an internal B run.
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
            base = both+[sign*(i+j-r)]+ends(cap)
            if not large:
                # A cyclic window pads the union of ends to size r.
                d = X-j-w-PAD*(r-i-j)
                base += tests(r,d,r)
            grids = [('free',[])] if internal else [('right',[e-r]),('left',[j-i,e-i+j-r])]
            for label,grid in grids:
                key = f"both.{internal}.{large}.{label}"
                yield from interior(key,base+grid,'B',V,False)

    # At least one end has length >= r. Orient with i >= r.
    base = common+[i-r,i+g-r-T]+ends(i+j)
    base += tests(j,X-j)+tests(i,Y-i,i)+tests(i+j-r,X-j-T+g)
    extra = {
        'B': [Y-i-r]+tests(i+r,Y-i-r,i+r),
        'A': [X-j-r]+tests(j+r,X-j-r,j+r),
        'terminal': [H-1],
    }
    for side,condition in extra.items():
        short = base+condition+[r-j,w-T]
        length = (j if side=='A' else i)+r
        for k,(lo,hi) in enumerate(zip(BINS,BINS[1:])):
            # lo <= (i-r)/i <= hi, and g+w*(i-r)/i > T-1/K.
            rows = short+[i-r-lo*i,hi*i-i+r,
                          g+i-r-lo*(i-w)-T+ETA,g+hi*w-T+ETA]
            yield from interior(f"short.{side}.{k}",rows,side,length,True)
        if side!='A':
            long = base+condition+[j-r,j+w-r-T]
            long += tests(j,X-j,j)+tests(i+j-r,Y-i-T+w)
            yield from interior(f"long.{side}",long,side,length,True)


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
    if (RATIO-Q(2,3))/2 < Q(11,100):
        raise ArithmeticError("initial precision")
    if not RATIO < Q(17777,20000) < Q(8,9):
        raise ArithmeticError("no slack for rounding")


    u,v = slopes([(3,40)])[0]
    if (u-PAD*v)*(RATIO-Q(1,3)) <= Q(1,3)+ETA:
        raise ArithmeticError("padding bound")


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


if __name__=="__main__":
    main()
