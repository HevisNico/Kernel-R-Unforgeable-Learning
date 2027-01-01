"""Rereading an unoriented chain. Standard library only, Python 3.10+.

Small exhaustive checks use rational weights. Larger finite-volume tables use
the exact count kernel with floating point probabilities, no path sampling.
"""
from collections import defaultdict
from fractions import Fraction as Q
from operator import mul
from itertools import product
from math import atanh, ceil, cosh, exp, fsum, isclose, log, prod, sinh, sqrt, tanh


def z(x):
    return 1+2*cosh(x)


def response(beta, m):
    return 2*sinh(beta*m)/z(beta*m)


def mark(a, b, c):
    assert a != c
    return int(a == b)-int(b == c)


def stitch(a, c, u):
    assert a != c
    return a if u == 1 else c if u == -1 else 3-a-c


def counts(n):
    v = [1]
    for _ in range(n):
        tmp = [0]*(len(v)+2)
        for j,c in enumerate(v):
            for d in range(3):
                tmp[j+d] += c
        v = tmp
    assert sum(v)==3**n and v==v[::-1]
    return v


def exact_checks():
    # The base is exp(beta/n), chosen rational here.
    n, base = 2, Q(2)
    states = list(product((-1,0,1), repeat=n))

    def den(x):
        b = base**sum(x)
        return (1+b+1/b)**n

    def transition(x,y):
        return base**(sum(x)*sum(y))/den(x)

    for x in states:
        assert sum(transition(x,y) for y in states)==1
        for y in states:
            assert den(x)*transition(x,y)==den(y)*transition(y,x)

    def weight(path):
        return den(path[0])*prod(transition(x,y) for x,y in zip(path,path[1:]))

    # Sum over all sign paths without assuming independence of the ends.
    totals = defaultdict(Q)
    aligned = defaultdict(Q)
    for path in product(states,repeat=4):
        reflected = tuple(tuple(-j for j in v) for v in reversed(path))
        flipped = reflected[::-1]
        w = weight(path)
        assert w==weight(reflected)==weight(flipped)
        k = tuple(map(sum,path))
        # Recover every relative sign from the squared unsigned block sums.
        def block(i,j):
            return abs(sum(k[i:j]))**2
        for i in range(len(k)):
            for j in range(i+1,len(k)):
                cross = block(i,j+1)-block(i+1,j+1)-block(i,j)+block(i+1,j)
                assert cross == 2*k[i]*k[j]
        if k[0]*k[-1]:
            key = tuple(map(abs,k))
            totals[key] += w
            if k[0]*k[-1]>0:
                aligned[key] += w
        # Every contiguous temporal block and every nonempty site subset.
        for start,end in ((0,1),(1,2),(0,2)):
            s = [sum(x[start:end]) for x in path]
            t = [sum(x[start:end]) for x in flipped]
            for i in range(4):
                for j in range(i+1,5):
                    assert abs(sum(s[i:j]))==abs(sum(t[i:j]))
    for key in totals:
        b = [base**(2*i*j) for i,j in zip(key,key[1:])]
        corr = prod((v-1)/(v+1) for v in b)
        assert aligned[key]/totals[key] == (1+corr)/2
    print(f"Rational path checks: {len(states)**4} paths, {len(totals)} magnitude records")

    # Lift the score to actual traces at a single site.
    rows = 0
    for anchors in product(range(3), repeat=5):
        if any(a==b for a,b in zip(anchors,anchors[1:])):
            continue
        for sides in product((-1,0,1), repeat=4):
            movie = [anchors[0]]
            for a,c,u in zip(anchors,anchors[1:],sides):
                y = stitch(a,c,u)
                movie.extend([y,c])
            def scores(movie):
                return tuple(mark(*movie[k:k+3]) for k in range(0,8,2))
            assert scores(movie)==sides
            assert scores(movie[::-1])==tuple(-i for i in sides[::-1])
            rows += 1
    assert rows==3*2**4*3**4
    print(f"Raw single-site histories under reversal: {rows}")


def bridge():
    beta, n, a = 2,100,.60
    print("Middle imbalance   conditional endpoint agreement")
    for r in (0,1,2,3,4):
        assert r/n < .3 < a
        prob = (1+tanh(beta*a*r)**2)/2
        print(f"{r:16}   {prob:.9f}")
    target = .99
    r = ceil(atanh(sqrt(2*target-1))/(beta*a))
    assert r==3 and tanh(beta*a*(r-1))**2 < 2*target-1 <= tanh(beta*a*r)**2
    print("First imbalance reaching 99%:", r)
    # Score imbalance is not activity. Every row below can have 100 copies.
    for r in (0,2,4):
        sites = [1]*((n+r)//2)+[-1]*((n-r)//2)
        assert sum(sites)==r and all(sites)


def fixed_point(beta):
    if beta <= 1.5:
        return 0.
    lo, hi = 0.,1.
    for _ in range(60):
        m = (lo+hi)/2
        if response(beta,m)>m:
            lo = m
        else:
            hi = m
    return (lo+hi)/2


def finite(n,beta,steps=40):
    # k denotes the sum of n signs. Width n is a multiple of ten.
    assert n%10==0
    c = counts(n)
    ks = range(-n,n+1)
    logs = [log(v) for v in c]
    rows = []
    for k in ks:
        b = beta*k/n
        row = [exp(logs[j+n]+b*j-n*log(z(b))) for j in ks]
        assert abs(fsum(row)-1)<2e-12
        assert abs(fsum(v*j/n for j,v in zip(ks,row))-response(beta,k/n))<2e-12
        rows.append(row)
    weights = [exp(logs[k+n]+n*log(z(beta*k/n))-n*log(9)) for k in ks]
    w = fsum(weights)
    pi = [v/w for v in weights]
    for i in range(2*n+1):
        for j in range(i):
            assert isclose(pi[i]*rows[i][j],pi[j]*rows[j][i],rel_tol=1e-10,abs_tol=1e-295)

    # Starting at zero, hit |m| >= .3 by 'steps'. Separately compute the
    # probability of staying >= .3 for 100 more layers starting exactly at .3.
    a = 3*n//10
    def survival(indices, start, duration):
        loc = [i+n for i in indices]
        v = [float(i==start+n) for i in loc]
        columns = [[rows[i][j] for i in loc] for j in loc]
        logp = 0.
        for _ in range(duration):
            v = [sum(map(mul,v,col)) for col in columns]
            scale = fsum(v)
            logp += log(scale)
            v = [p/scale for p in v]
        return min(0.,logp)
    hit = 1-exp(survival(range(-a+1,a),0,steps))
    logstay = survival(range(a,n+1),a,100)
    # Stationary probability of crossing from |s|=0 to 1 or back at one site.
    # Conditional on the sum k, all ternary words are equiprobable.
    # Given the current column, the probability of a new neutral mark is 1/Z.
    fine = 0.
    c1 = counts(n-1)
    for k,pk in zip(ks,pi):
        p0 = c1[n-1+k]/c[n+k] if abs(k)<n else 0.
        q0 = 1/z(beta*k/n)
        fine += pk*(p0*(1-q0)+(1-p0)*q0)
    coarse = fsum(pi[i+n]*fsum(rows[i+n][j+n] for j in ks
                  if (abs(i)>=a)!=(abs(j)>=a)) for i in ks)
    assert 0<coarse<1 and 0<fine<1
    if beta==0:
        q = sum(c[j+n] for j in range(-a+1,a))/3**n
        assert abs(coarse-2*q*(1-q))<1e-12 and abs(fine-4/9)<1e-12
        assert abs(hit-(1-q**steps))<1e-12
        assert abs(logstay-100*log(sum(c[j+n] for j in range(a,n+1))/3**n))<1e-9
    return hit,logstay,fine,coarse


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    exact_checks()
    bridge()
    for beta in (0.,1.,1.5,1.51,2.,4.):
        x = fixed_point(beta)
        assert abs(response(beta,x)-x)<1e-14
        assert (x > 0) == (beta>1.5)
        for i in range(1,1000):
            a = i/1000
            assert (response(beta,a)>a) == (a<x)
    print("Fixed point for beta 2: %.10f" % fixed_point(2))
    print("   n  beta     hit by 40        stay 100   fine change   group change")
    for n in (20, 50, 100, 200):
        for beta in (0.,1.,1.5,2.):
            a,b,c,d = finite(n,beta)
            stay = f"{exp(b):.7g}" if b > -680 else f"10^({b/log(10):.3f})"
            print(f"{n:4}  {beta:4.1f}     {a:.8f}  {stay:>14}   {c:.8f}    {d:.7g}")

