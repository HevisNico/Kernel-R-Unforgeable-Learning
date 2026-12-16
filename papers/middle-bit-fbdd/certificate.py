"""Exact verifier for the finite cut lemma. Run python3 certificate.py.
Only the optional --generate step imports scipy and numpy.
Every linear expression is a constant followed by ten variable coefficients.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
import sys

FILE = Path(__file__).with_name("cuts.json")
ROWS = [(862, 0, 400), (875, 400, 430), (890, 430, 460),
        (900, 460, 490), (920, 490, 543), (945, 543, 570),
        (970, 570, 600), (1000, 600, 0), (890, -1, 0)]
ETA = Q(1,100000)
RATIO = Q(9999,10000)
THETA = [(1,4),(1,8),(1,6),(1,5),(1,16),(9,40),(1,12)]
VARS = "1 X r e f a b i j w g".split()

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

one,X,r,e,f,a,b,i,j,w,g = [Lin(Q(u==v) for u in VARS) for v in VARS]

def log_lower(num,den):
    # floor(10000 log2(num/den)), exact for num >= den.
    if num < den or den < 1:
        raise ValueError("invalid log ratio")
    return Q((num**10000//den**10000).bit_length()-1,10000)

SLOPES=[(log_lower(2*(v-u),v),log_lower(v-u,u)+Q(1,10000)) for u,v in THETA]

def systems():
    # A row z is the inequality z >= 0. Unit-box bounds are implicit.
    for index,(hh,prev,nxt) in enumerate(ROWS):
        H=Q(hh,1000)
        T=H-Q(2,3)
        Y=H-X
        m=Q(19,100)
        if not prev:
            incoming=[[]]
        elif prev<0:
            incoming=[[w-m,g-m]]
        else:
            d=Q(prev,1000)
            incoming=[[w-m,i+g-d],[g-m,j+w-d]]
        for ix,iy in [(0,0),(0,1),(1,1)]:
            # At least one internal run on the indicated side.
            # When neither side has one, orient so that e >= r.
            pure=(ix+iy==0)
            sizes=[(1,0),(1,1)] if pure else list(product([0,1],repeat=2))
            outside=[[]] if not (nxt and pure) else [[Q(nxt,1000)-i-g],[m-w]]
            for (le,lf),inc,out,large in product(sizes,range(len(incoming)),
                                                range(len(outside)),[0,1] if pure else [0]):
                name=f"{index+1}.{ix}{iy}.{le}{lf}.{inc}.{out}.{large}"
                R=[Y,Q(1,3)-r,e-a,f-b,X-a,X-b,Y-a,Y-b,
                   2*r-(RATIO-H+a),2*r-(RATIO-H+b),2*r-(RATIO-H+w+g),
                   a+b-T,e+f-r-T,
                   e-r if le else r-e, f-r if lf else r-f,
                   b+le*(e-r)-T, a+lf*(f-r)-T,
                   e-i,f-j,i-w,j-g,a-w,b-g,X-j-w,Y-i-g,
                   e-i-a+w,f-j-b+g]
                if not ix:
                    R.extend([j-f,g-b])
                if not iy:
                    R.extend([i-e,w-a])
                U=f+ix*r
                V=e+iy*r
                R.extend([X-U,Y-V])
                # Each pair is (available length, upper bound on queries).
                options=[(1-U if ix or lf else 1-r, X-U),
                         (1-V if iy or le else 1-r, Y-V),
                         (1-e if le else 1-r, X-a),
                         (1-f if lf else 1-r, Y-b)]
                if pure:
                    R.extend([X-f-a,Y-e-b,2*r-(RATIO-H+a+b),
                              e+f-2*r if large else 2*r-e-f])
                    options.extend([(1-e-f,X-f-a),(1-e-f,Y-e-b)])
                    L=1-e-f+r if large else 1-r
                    options.append((L,X-f-T+b))
                    if lf:
                        options.append((L,Y-e-T+a))
                for L,d in options:
                    for c,k in SLOPES:
                        R.append(r+ETA+k*d-c*(L-1+RATIO))
                R.extend(incoming[inc])
                R.extend(outside[out])
                yield name,R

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

def main():
    generate=sys.argv[1:]==["--generate"]
    if sys.argv[1:] and not generate:
        raise SystemExit("usage: python3 certificate.py [--generate]")
    data={} if generate else json.loads(FILE.read_text())
    seen=set()
    counts=[0]*len(ROWS)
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
        counts[int(name.split('.')[0])-1]+=1
    if seen!=set(data):
        raise ArithmeticError("wrong coverage")
    if generate:
        FILE.write_text(json.dumps(data,sort_keys=True,indent=None).replace(']], "',']],\n"')+'\n')
    print("depths in thousandths", [r[0] for r in ROWS])
    print("cases per row",counts)
    print("verified",len(seen),"systems and",used,"positive integer multipliers")
    print("PASS using exact rational arithmetic")

if __name__=="__main__":
    main()
