"""Family testing the three weighted responses on the same satisfiable input."""
from math import isqrt
import simultaneous as sg


def parameters(n):
    if n < 16 or n & (n-1) or (n.bit_length()-1)%2:
        raise ValueError("n must be 4^r >= 16")
    def parity(z):
        return 1-2*(z.bit_count()%2)
    a=[parity(i & (i>>1) & ((n-1)//3)) for i in range(n)]
    c=[1-2*(k&1) for k in range(n)]
    def eps(j,k):
        return -1 if (j,k) in ((0,1),(1,0)) else 1
    # The diagonal matching is followed by one free sign per pair.
    u=[]
    for j in range(n):
        change=sum((eps(j,k)+eps(k,j))*a[j^k]*u[k] for k in range(j))
        u.append(c[j] if c[j]*change>=0 else -c[j])
    # Choose the balanced gate signs by conditional expectation.
    H=[[eps(j,i^j)*u[j]*u[i^j] for j in range(n)] for i in range(n)]
    d=[1,1,-1,-1]
    totals=[sum(di*entry for di,entry in zip(d,row)) for row in H]
    for j in range(4,n,2):
        inc=[row[j]-row[j+1] for row in H]
        sign=1 if sum(x*y for x,y in zip(totals,inc))<=0 else -1
        d.extend([sign,-sign])
        totals=[x+sign*y for x,y in zip(totals,inc)]
    assert sum(d)==0 and sum(x*x for x in totals)<=n*(2*n+8)
    return a,c,eps,d,u


def instance(n):
    a,c,eps,d,u=parameters(n)
    F=[]
    # Spin +1 means bit zero. The first literal is true iff X_i=d_j.
    for j in range(n):
        for k in range(n):
            i=j^k
            sign=-d[j]*a[i]*c[k]*eps(j,k)
            for s in (1,-1):
                F.append((-d[j]*(i+1),s*(n+j+1),-s*sign*(2*n+k+1)))
    witness={i+1:int(t<0) for i,t in enumerate(a+[1]*n+c)}
    assert all(sg.tw.true(cl,witness) for cl in F)
    return F,witness


def fast_scores(n):
    """Integer scores in units f/2. For the tilt the upper bound assumes X=+."""
    a,c,eps,d,u=parameters(n)
    # The linear rule chooses X=+, then all Y's, then all Z's.
    Y=[1 if sum(a[j^k]*c[k]*eps(j,k)*(1-d[j]) for k in range(n))>=0 else -1
       for j in range(n)]
    linear=sum(abs(sum(a[j^k]*c[k]*eps(j,k)*(1-d[j])*Y[j] for j in range(n)))
               for k in range(n))
    quad=sum(a[j^k]*eps(j,k)*u[j]*u[k] for j in range(n) for k in range(n))
    cubic=sum(abs(sum(d[j]*eps(j,i^j)*u[j]*u[i^j] for j in range(n)))
              for i in range(n))
    return linear, quad+cubic


def compare(n, do_tilt=True):
    F,w=instance(n)
    vs,encoded=sg.masks(F)
    f=sg.objective(encoded,[1]*len(F))
    v=sg.linear(f,len(vs))
    p=sg.parallel(f,len(vs))
    assert v & ((1<<n)-1)==0
    assert (sg.evaluate(f,v)//2,sg.evaluate(f,p)//2)==fast_scores(n)
    assert sg.evaluate(f,sum(w[i+1]<<i for i in range(3*n)))==2*n*n
    values=[sg.evaluate(f,v),sg.evaluate(f,p)]
    if do_tilt:
        t=sg.tilted(f,len(vs))
        assert t & ((1<<n)-1)==0
        values.append(sg.evaluate(f,t))
    assert max(values) <= 8*n*isqrt(n)
    return values


if __name__=='__main__':
    for n in (16,64,256):
        vals=compare(n,do_tilt=n==16) if n<=64 else [2*v for v in fast_scores(n)]
        print('n =',n,'clauses =',2*n*n,'scores (linear, parallel, tilt if run) =',vals)
