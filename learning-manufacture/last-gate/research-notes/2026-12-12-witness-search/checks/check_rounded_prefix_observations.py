"""Rounding and assembly checks. Run with assertions enabled."""
from itertools import product, combinations
from random import Random
from math import cos, cosh, acos, acosh
assert __debug__

def round_data(v, r, t, j):
    width = 4*t*(r+1)
    cell, residue = divmod(v+4*t*j, width)
    return cell, t <= residue < width-t

def grids():
    windows = vectors = 0
    for r in range(1, 21):
        for t in range(1, 7):
            width = 4*t*(r+1)
            for x in range(width):
                assert sum(not round_data(x,r,t,j)[1] for j in range(r+1)) <= 1
                for j in range(r+1):
                    seq = [round_data(x+i,r,t,j) for i in range(t+1)]
                    assert len({c for c,active in seq if active}) <= 1
                    assert sum(a[1] != b[1] for a,b in zip(seq,seq[1:])) <= 1
                    windows += 1
    for r in (1,2,3):
        for t in (1,2,3):
            width = 4*t*(r+1)
            bad = [{j for j in range(r+1) if not round_data(x,r,t,j)[1]} for x in range(width)]
            for v in product(range(width),repeat=r):
                assert len(set.union(*(bad[x] for x in v))) <= r
                vectors += 1
    print("Windows and vectors",windows,vectors)

def assemble():
    # Small binary code with check symbols given by two block sums.
    r,t=2,2
    width=4*t*(r+1)
    L=width+4
    N=r*L
    rng=Random(127125)
    def counts(y):
        return tuple(sum(y[b*L:(b+1)*L]) for b in range(r))
    def grid(y,j):
        pairs=[round_data(s,r,t,j) for s in counts(y)]
        return tuple(v for v,active in pairs),all(active for v,active in pairs)
    def codeword(letters):
        return tuple(v for x in letters for v in (1-x,)+(x,)*(L-1))
    words=[codeword(v) for v in product((0,1),repeat=r)]
    lookup=[{grid(y,j)[0]:y for y in words} for j in range(r+1)]
    assert all(len(table)==len(words) for table in lookup)
    default=words[0]
    def trial(y,j):
        vec,g=grid(y,j)
        gated=vec if g else (0,)*r
        candidate=lookup[j].get(gated, default)
        passed=g and candidate==y
        return g,gated,candidate,passed
    seen=choices=0
    bases=words+[tuple(rng.randrange(2) for _ in range(N)) for _ in range(6)]
    for C in combinations(range(N),t):
        for base in bases:
            inputs=[]
            for x in product((0,1),repeat=t):
                w=list(base)
                for i,b in zip(C,x):w[i]=b
                inputs.append(tuple(w))
            trials=[[trial(y,j) for j in range(r+1)] for y in inputs]
            for j in range(r+1):
                for flag in (False,True):
                    assert len({z[j][1:3] for z in trials if z[j][0]==flag})<=1
            ok=[any(test[3] for test in row) for row in trials]
            assert ok==[y in words for y in inputs]
            assert sum(ok)<=1
            choices+=sum(ok)
            seen+=len(inputs)
    print("Inputs and acceptances",seen,choices)

def formula():
    # Check both margins and the normalization of the outer polynomial.
    def T(d,x):
        return cos(d*acos(x)) if abs(x)<=1 else cosh(d*acosh(x))
    N=0
    for width in (2,10,50,100):
        for degree in (2,5,20,45):
            s=(width+.5)/(width-.5)
            denom=T(degree,s)
            for i in range(1001):
                x=width*i/1000
                arg=(width+.5-2*x)/(width-.5)
                p=T(degree,max(-1,arg))/denom
                assert -1/denom-1e-10 <= p <= 1+1e-10
                if x>=.5:assert abs(p)<=1/denom+1e-10
                if x==0:assert abs(p-1)<1e-10
                N+=1
    print("Normalization points",N)

if __name__=="__main__":
    grids()
    assemble()
    formula()
