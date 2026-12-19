"""Finite checks for Memory without a clock. Run with Python 3, NumPy and SciPy."""
from collections import Counter
from itertools import product
from math import log2, pi, sqrt

import numpy as np
from scipy.linalg import expm, expm_frechet
from scipy.special import roots_legendre, xlogy


def lessons():
    for x in range(2):
        pairs = [(0,x), (1,1-x), (0,1-x), (1,x)]
        for deletion in (False, True):
            w = [0]*4
            scores = []
            for a,d in pairs:
                if deletion and a == 0:
                    continue
                score = w[a] + w[2+d]
                scores.append(score)
                if score < 1:
                    w[a] += 1
                    w[2+d] += 1
            if deletion:
                assert w == [0,1,x,1-x]
            else:
                assert w == [1,1,1,1] and scores == [0,0,2,2]
    print("Both orders give scores 0,0,2,2. One deletion recovers the writing partner.")


def exact():
    for m in (3, 5, 8):
        for k in (1,2,3):
            pairs, rel, live, anchored = (Counter() for _ in range(4))
            for x in product(range(m), repeat=k):
                for lag in range(1, m+1):
                    y = tuple((w+lag) % m for w in x)
                    diff = tuple((v-y[0]) % m for v in y[1:])
                    assert diff == tuple((v-x[0]) % m for v in x[1:])
                    pairs[x,y] += 1
                    live[x[0], y] += 1
                    rel[x[0], diff] += 1
                    if k>1:
                        anchored[x[1],y] += 1
                        assert (y[0]-y[1]+x[1]) % m == x[0]
            assert len(pairs) == m**(k+1) and set(pairs.values()) == {1}
            assert len(live) == m**(k+1) and set(live.values()) == {1}
            assert len(rel) == m**k and set(rel.values()) == {m}
            if k>1:
                assert set(anchored.values()) == {1}
    print("Exact cyclic counts for M = 3,5,8 and k = 1,2,3. All marginal and reference checks passed.")


def H(p):
    p = np.asarray(p)
    assert p.min() > -1e-10 and abs(p.sum() - 1) < 1e-9
    p = np.maximum(p,0)
    return -xlogy(p,p).sum()/np.log(2)


def mean_exp(z):
    out = np.ones_like(z)
    np.divide(np.expm1(z), z, where=z!=0, out=out)
    return out


def ring(n):
    M = 2**n
    T = M/2
    th = 2*pi*np.fft.fftfreq(M)
    z = T*(-8*np.sin(th/2)**2 - 2j*np.sin(th))
    p = np.fft.ifft(mean_exp(z)).real
    pp = np.fft.ifft2(mean_exp(z[:,None]+z[None,:])).real
    assert np.max(abs(p-pp.sum(axis=0))) < 1e-11
    J1, J2 = n-H(p), 2*n-H(pp)
    assert abs(J2-2*J1 - (2*H(p)-H(pp))) < 1e-10
    assert J2 >= 2*J1-1e-9
    def average(order):
        nodes, weights = roots_legendre(order)
        x = (nodes+1)/2
        return n - sum(a*w*H(np.fft.ifft(np.exp(z*a*a)).real)
                       for a,w in zip(x,weights))
    dated = average(192)
    assert abs(dated-average(384)) < 2e-7
    C1, C2 = dated-J1, 2*dated-J2
    assert -1e-8 <= C1 <= C2+1e-8 <= 2*C1+2e-8
    assert abs(H(np.outer(p,p))-2*H(p)) < 1e-8
    bound = log2(1+min(sqrt(4*T),pi/2*H(np.fft.ifft(np.exp(z)).real)*np.log(2)+sqrt(T)))
    assert C1 <= bound+1e-8
    print(f"{n:2d} {J1:10.6f} {J2:10.6f} {2*J1:10.6f} {dated:10.6f} {C1:10.6f} {bound:10.6f}")


def generator_checks():
    # Graphs include missing reverse edges. Rates are deterministic rational numbers.
    count = 0
    for m in (3,4,6):
        for seed in range(8):
            idx = np.arange(m)
            i,j = np.indices((m,m))
            Q = ((i+1)*(j+3) + seed*(i+3*j+2) + 1) % 13 / 5
            if seed % 3 == 0:
                Q = np.triu(Q,1) + np.roll(np.eye(m),1,axis=1)
            if seed % 3 == 1:
                Q = Q + Q.T + 0.1
            if seed % 3 != 1:
                Q += .15*np.roll(np.eye(m), 1, axis=1)
            Q[idx,idx] = 0
            Q[idx,idx] = -Q.sum(1)
            mu = np.linalg.solve(np.vstack((Q.T[:-1],np.ones(m))),np.r_[np.zeros(m-1),1.])
            assert mu.min()>0 and np.abs(mu@Q).max()<1e-10
            F = mu[:,None]*Q
            np.fill_diagonal(F,0)
            d = np.divide(F-F.T,F+F.T,out=np.zeros_like(F),where=(F+F.T)>0)
            B = Q*d
            B[idx,idx] = -B.sum(1)
            S = Q-B
            psi, activity = (F*d**2).sum(), F.sum()
            assert np.max(abs(mu[:,None]*S-(mu[:,None]*S).T))<1e-10
            assert -1e-12 <= psi <= activity+1e-12
            if seed % 3 == 1:
                assert psi<1e-18
            def J(t):
                return mu[:,None]*expm(Q*t)
            def diss(t):
                pair=J(t)
                return -((pair@Q)*np.log(pair/np.outer(mu,mu))).sum()
            times = np.geomspace(.0001,30,83)
            curve = np.array([J(t) for t in (0.,*times)])
            for j0,t in enumerate(times):
                K=curve[j0+1]
                db = mu[:,None]*expm_frechet(Q*t,B*t,compute_expm=False)
                ds = mu[:,None]*expm_frechet(Q*t,S*t,compute_expm=False)
                assert abs(db).sum() <= sqrt(t*psi)+1e-9
                assert abs(db+ds-t*K@Q).sum() < 1e-9
                x=.41*t
                y=t-x
                assert abs(J(x)@S@expm(Q*y)).sum() <= sqrt(max(0,diss(x)*diss(y))) + 1e-9
                h = (H(K)-H(mu))*np.log(2)
                length = abs(np.diff(curve[:j0+2],axis=0)).sum()/2
                env = curve[:j0+2].max(axis=0).sum()
                assert env<=1+length+1e-10
                assert length <= min(sqrt(activity*t),pi/2*h+sqrt(psi*t))+1e-9
                count+=1
    print(f"{count} generator-horizon checks on 24 jump chains. Sampled lengths and envelopes passed.")


def reference_test():
    # Verify the forward-window rule by exact enumeration of a small chain.
    # Integer path masses use common denominator 32*8^6, initial state uniform.
    m,T,L=32,6,3
    P=np.zeros((m,m),dtype=np.int64)
    for i in range(m):
        P[i,i]=1
        P[i,(i+1)%m]=7
    # h is the best undated guess of the initial half-ring at a uniform visit.
    label=(np.arange(m)>=m//2).astype(int)
    def sum_lags(T):
        return sum(np.linalg.matrix_power(P,t)*8**(T-t) for t in range(1,T+1))
    mean=sum_lags(T)
    h=np.array([mean[label==w].sum(0) for w in range(2)]).argmax(0)
    future=sum_lags(T-L)
    dec=np.array([future[:,h==w].sum(1) for w in range(2)]).argmax(0)
    bad=fail=mass=0
    for x in range(m):
        for inc in product((0,1),repeat=T):
            states=(np.r_[0,np.cumsum(inc)]+x)%m
            weight=7**sum(inc)
            mass+=weight
            bad+=weight*int((h[states[1:]]!=label[x]).sum())
            fail+=weight*int((dec[states[:L+1]]!=label[x]).any())
    assert mass==m*8**T and fail*(T-L)<=2*bad<mass*(T-L)
    print(f"Forward-window rule over {m*2**T} paths. Mean error {bad/(T*mass):.6f}, path error {fail/mass:.6f}.")



def time_dimension_checks():
    """Directed, reversible, reducible and strongly nonuniform chains, pp. 15-16."""
    count = 0
    for m in (3, 5, 9):
        for kind in range(5):
            # A sum of cycles gives known balanced edge fluxes, even on rare states.
            a = np.zeros((m,m))
            def put(cycle, weight):
                cycle = list(cycle)
                if len(cycle) > 1:
                    a[cycle, np.roll(cycle,-1)] += weight
            put(range(m-(kind==3)), .6)
            if kind==1:
                put(reversed(range(m)), .6)
            if kind==2:
                put(range(m-1,0,-1), .25)
                put(range(0,m,2), 1.75)
            if kind==4:
                for i in range(1,m):
                    put([0,i], .1*i)
            mu = np.geomspace(1., (1.,.04,.01,.5,.0001)[kind],m)
            mu /= mu.sum()
            Q = a/mu[:,None]
            Q -= np.diag(Q.sum(axis=1))
            Q /= (-np.diag(Q)).max()
            a = mu[:,None]*Q
            np.fill_diagonal(a,0.)
            assert abs(a.sum(0)-a.sum(1)).max()<1e-14
            r = mu[None,:]*Q.T/mu[:,None]
            times = np.r_[0.,np.geomspace(.0001,200.,39)]
            law = np.array([mu[:,None]*expm(t*Q) for t in times])
            diag = np.diag(mu)
            def root_cost(f):
                h = np.sqrt(np.maximum(0,f))
                return (a[:,:,None]*(h[:,None,:]-h[None,:,:])**2).sum((0,1))
            def ave(P,t):
                # Exact integral identity via a block exponential at grid endpoints.
                b = np.zeros((m+1,m+1))
                b[:m,:m], b[:m,-1] = P*t, 1/mu
                return expm(b)[:m,-1]
            w,z = 1/mu,1/mu
            for t,G in zip(times[1:],law[1:]):
                w,z = np.maximum(w,ave(Q,t)),np.maximum(z,ave(r,t))
                for split in (.13,.5,.87):
                    f,g = expm(split*t*r),expm((1-split)*t*Q)
                    b,c = root_cost(f),root_cost(g)
                    direct = G@Q
                    assert abs(f.T@diag@Q@g-direct).max()<1e-10
                    rhs = np.sqrt(np.outer(f.sum(0)*b,g.sum(0)*c))
                    assert np.all(abs(direct)<=rhs+1e-10)
                    assert abs(direct).sum()<=m*sqrt(b.sum()*c.sum())+1e-10
                    count+=1
            for weight in (w,z):
                assert mu@np.log(weight)<=np.log(m)+1+1e-10
                for threshold in weight:
                    assert mu[weight>=threshold].sum()*threshold<=m+1e-8
            ent = np.array([H(p) for p in law])
            W = np.outer(mu,mu)*np.sqrt(np.outer(w,z))
            h = (ent[-1]-H(mu))*np.log(2)
            cap = 1+2*pi*h
            # Grid maxima on both sides only supply a diagnostic.
            assert (law.max(0)**2/W).sum() <= cap+1e-8
            for prob in (np.ones(len(times)),np.exp(-.4*np.arange(len(times))),
                         np.arange(len(times))**3, np.arange(len(times))%2):
                prob = prob/prob.sum()
                mix = np.einsum('t,tij->ij',prob,law)
                C,J = H(mix)-prob@ent,2*H(mu)-H(mix)
                assert 2*C+J<=log2(m*cap)+1/np.log(2)+1e-9
                I = (2*C+J)*np.log(2)-mu@(np.log(w)+np.log(z))/2
                logbox = np.zeros_like(mix)
                np.log(mix*W,out=logbox,where=mix>0)
                assert abs(I+2*(prob@ent)*np.log(2)+(mix*logbox).sum())<1e-8
                assert np.exp(I) <= (law.max(0)**2/W).sum()+1e-9
    print(f"{count} cycle derivative checks on 15 chains. Four priors per chain passed (16).")


def scales():
    # A one-way Poisson ring, equal mass per dyadic time interval.
    print("Dyadic prior on a one-way ring. Entries in bits.")
    print(" n          C          J       2C+J    n+log2 n")
    for n in (6,9,12):
        M = 2**n
        x = 2*pi*np.fft.fftfreq(M)
        z = -2*np.sin(x/2)**2-1j*np.sin(x)
        mix = np.zeros(M)
        cond = 0.
        nodes, weights = roots_legendre(24)
        for j in range(1,n-2):
            lo = 2**(j-1)
            p = np.fft.ifft(np.exp(z*lo)*mean_exp(z*lo)).real
            H(p)
            mix += p/(n-3)
            cond += sum(w*H(np.fft.ifft(np.exp(z*lo*(u+3)/2)).real)
                        for u,w in zip(nodes,weights))/(2*(n-3))
        C,J = H(mix)-cond,n-H(mix)
        assert 2*C+J<=n+log2(1+2*pi*n*np.log(2))+1/np.log(2)
        print(f"{n:2d} {C:10.6f} {J:10.6f} {2*C+J:10.6f} {n+log2(n):10.6f}")


if __name__ == "__main__":
    lessons()
    exact()
    reference_test()
    generator_checks()
    print("Ring rates 3 and 1. Uniform time on [0,M/2]. All entries in bits.")
    print(" n         J1         J2  separateU      dated         C1  bound(12)")
    for n in (4,6,8,10):
        ring(n)
    time_dimension_checks()
    scales()
