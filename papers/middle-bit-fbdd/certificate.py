"""Exact verifier for the finite cut lemma. Run python3 certificate.py.
Only the optional --generate step imports scipy and numpy.
Every linear expression is a constant followed by eleven variable coefficients.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
import sys

FILE = Path(__file__).with_name("cuts.json")
ROWS = [(777,0,280), (800,280,334), (823,334,365), (843,365,398),
        (865,398,435), (890,435,540), (950,540,610), (1000,610,0),
        (0,0,0)]
BINS = [Q(t,1000) for t in (0,125,200,250,300,340,400,500,1000)]
COSINE = [(Q(53,100),Q(1323,1000)), (Q(46,100),Q(1))]
ETA = Q(1,100000)
RATIO = Q(9522,10000)
THETA = [(1,4),(1,8),(1,6),(1,5),(1,16),(9,40),(1,12)]
VARS = "1 X r e f a b i j w g z".split()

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

one,X,r,e,f,a,b,i,j,w,g,z = [Lin(Q(u==v) for u in VARS) for v in VARS]

def log_lower(num,den):
    # floor(10000 log2(num/den)), exact for num >= den.
    if num < den or den < 1:
        raise ValueError("invalid log ratio")
    return Q((num**10000//den**10000).bit_length()-1,10000)

SLOPES=[(log_lower(2*(v-u),v),log_lower(v-u,u)+Q(1,10000)) for u,v in THETA]

def systems():
    # The crossing case uses H in [777/1000,889/1000] as an eleventh variable.
    for index,(hh,prev,nxt) in enumerate(ROWS):
        crossing = hh == 0
        if crossing:
            height = Q(777,1000)+Q(112,1000)*z
            incoming = [[w-height+Q(2,3), g-height+Q(2,3)]]
        else:
            height = Q(hh,1000)*one
            d = Q(prev,1000)
            incoming = [[i+g-d],[j+w-d]] if prev else [[]]
            if hh == 1000:
                incoming[0].append(w-Q(26,100))
                incoming[1].append(g-Q(26,100))
        T=height-Q(2,3)
        Y=height-X
        for ix,iy in [(0,0),(0,1),(1,1)]:
            pure = not (ix or iy)
            if pure and crossing:
                # The two edge runs alone give the next threshold in this case.
                continue
            sizes=[(1,0),(1,1)] if pure else list(product([0,1],repeat=2))
            outside=[[]]
            if pure and nxt:
                outside=[[Q(nxt,1000)-i-g]]
                if hh==950:
                    outside.append([Q(26,100)-w])
            for (le,lf),inc,out,large in product(sizes,range(len(incoming)),
                                                range(len(outside)),[0,1] if pure else [0]):
                name=f"{index+1}.{ix}{iy}.{le}{lf}.{inc}.{out}.{large}"
                R=[Y,Q(1,3)-r,e-a,f-b,X-a,X-b,Y-a,Y-b,
                   2*r-(RATIO-height+a),2*r-(RATIO-height+b),2*r-(RATIO-height+w+g),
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
                # (core size, outside query bound, max(core size,r) if used).
                options=[(U,X-U,U if ix or lf else r),
                         (V,Y-V,V if iy or le else r),
                         (e,X-a,e if le else r),(f,Y-b,f if lf else r)]
                ends = i+j if (not iy and le) or (not ix and lf) else None
                options.extend([(i+j,X-j-w,ends),(i+j,Y-i-g,ends)])
                if pure:
                    R.extend([X-f-a,Y-e-b,2*r-(RATIO-height+a+b),
                              e+f-2*r if large else 2*r-e-f])
                    # The end union was included above. The trimmed version
                    # may use a weaker length in the cosine test.
                    cap=e+f-r if large else r
                    options.append((cap,X-f-T+b,cap))
                    if lf:
                        options.append((cap,Y-e-T+a,cap))
                for size,d,cap in options:
                    if cap is not None:
                        for c,k in SLOPES:
                            R.append(r+ETA+k*d-c*(RATIO-cap))
                    for c,k in COSINE:
                        R.append(r+ETA+k*d-c*(RATIO-size))
                R.extend(incoming[inc])
                R.extend(outside[out])
                if le==lf:
                    yield name+".0",R
                    continue
                # Use the improved count on the longer set. Intervals overlap
                # at endpoints to include both possible choices on ties.
                L,P,other=(e,a,b) if le else (f,b,a)
                for k,(lo,hi) in enumerate(zip(BINS,BINS[1:])):
                    yield name+f".{k}",R+[
                        L-r-lo*(2*L-P),hi*(2*L-P)-L+r,
                        L-r+other-T-lo*(L-P),Q(1,2)*(L-r+hi*P)+other-T]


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

def check_transitions():
    """Verify the scalar inequalities used between the finite systems."""
    fixed = ROWS[:-1]
    if ROWS[-1] != (0,0,0) or fixed[0][0] != 777 or fixed[-1][0] != 1000:
        raise ArithmeticError("wrong endpoint")
    if BINS[0]!=0 or BINS[-1]!=1 or any(l>=u for l,u in zip(BINS,BINS[1:])):
        raise ArithmeticError("incomplete ratio partition")
    for (hh,_,nxt),(next_h,entry,_) in zip(fixed,fixed[1:]):
        if not (hh < next_h and nxt == entry):
            raise ArithmeticError("inconsistent progression")
        H = Q(hh,1000)
        if H - Q(1,3) <= Q(nxt,1000):
            raise ArithmeticError("terminal threshold")
        if H < Q(8,9) and Q(3,2)*H + RATIO/2 - Q(4,3) <= Q(nxt,1000):
            raise ArithmeticError("crossing threshold")
        if RATIO-H < Q(2,1000):
            raise ArithmeticError("initial precision at a fixed depth")
    if Q(950,1000) - Q(2,3) <= Q(26,100) or RATIO-1+Q(26,100)<Q(2,1000):
        raise ArithmeticError("entry to the final depth")
    if Q(889,1000) <= Q(8,9) or (RATIO+Q(889,1000)-Q(4,3))/2 > Q(1,3):
        raise ArithmeticError("crossing range")
    if not Q(7,20) < Q(10000,28569) or Q(28569,30000) <= RATIO:
        raise ArithmeticError("no slack for rounding")


def main():
    check_transitions()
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
    print("fixed depths in thousandths", [row[0] for row in ROWS[:-1]])
    print("cases per row",counts)
    print("verified",len(seen),"systems and",used,"positive integer multipliers")
    print("PASS using exact rational arithmetic")

if __name__=="__main__":
    main()
