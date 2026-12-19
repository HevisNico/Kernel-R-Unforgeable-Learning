"""Small deterministic diagnostics for What does the graph decide?
These calculations test finite identities. They are not asymptotic proofs.
Requires Python 3.10+ and NumPy.
"""
from itertools import product, combinations
from math import log2, exp
from fractions import Fraction as Q
import numpy as np

def close(a,b):
    np.testing.assert_allclose(a,b,rtol=3e-11,atol=2e-12)

def h(p):
    return -p*log2(p)-(1-p)*log2(1-p)

def constants():
    p,theta,u=.1,.6,.25
    c=1-h(p)
    g=(.5-p)*log2((1-p)/p)
    a=theta*(.5*g+.25*h(p))
    assert round(a,5)==.45074
    assert round(theta*c/u,4)==1.2744
    assert round(theta*min(c,.5)/u,4)==1.2
    print(f"Example densities per site   pairs {theta*c/u:.9f}   movie {theta*min(c,.5)/u:.9f}")
    print(f"Mixed pattern exponent       {a:.9f}")

def model():
    # The first bit is freshly biased. The second copies the old first with noise.
    p,alpha=Q(1,10), Q(13,20)
    beta=p+(1-2*p)*alpha
    def prob(bit,t):
        return t if bit else 1-t
    states=list(product(range(2),repeat=2))
    pi=np.array([prob(x,alpha)*prob(y,beta) for x,y in states],dtype=object)
    P=np.array([[prob(u,alpha)*prob(v^x,p) for u,v in states] for x,y in states],dtype=object)
    assert (pi@P==pi).all() and (P@P==pi[None,:]).all()
    assert min(P.flat)>0 and sum(pi)==1 and len(set(pi))==4
    pi,P=pi.astype(float),P.astype(float)
    J=pi[:,None]*P
    i=np.log2(P/pi)
    s=np.log2(J/J.T)
    rho=np.linalg.svd(J/np.sqrt(np.outer(pi,pi)),compute_uv=False)[1]
    close((i*J).sum(),h(float(beta))-h(float(p)))
    assert .1<rho<1
    print("Nonuniform four-state model  stationarity and two-step reset exact over rationals")
    print(f"One-step means               I {(J*i).sum():.9f}   D {(J*s).sum():.9f}   rho {rho:.9f}")
    return pi,P,J,i,s

def paths(pi,P,J,i,s):
    T=5
    R=J.T/pi[:,None]
    bases=np.stack([P,R,np.broadcast_to(pi,P.shape)])
    words=np.array(list(product(range(3),repeat=T)))
    paths=np.array(list(product(range(4),repeat=T+1)))
    x,y=paths[:,:-1],paths[:,1:]
    forward=pi[paths[:,0]]*P[x,y].prod(1)
    Qw=np.empty((len(words),len(paths)))
    inc=np.zeros_like(Qw)
    for k,w in enumerate(words):
        Qw[k]=pi[paths[:,0]]*bases[w[None,:],x,y].prod(1)
        inc[k]=((w==1)*s[x,y]+(w==2)*i[x,y]).sum(1)
    close(Qw.sum(1),1)
    close(np.log2(forward/Qw),inc)
    means=(words==1).sum(1)*(s*J).sum()+(words==2).sum(1)*(i*J).sum()
    close(inc@forward,means)
    L=np.abs(inc-means[:,None]).max(0)
    majorant=(np.abs(s[x,y]-(s*J).sum())+np.abs(i[x,y]-(i*J).sum())).sum(1)
    assert np.all(L<=majorant+1e-10)
    r=L[np.argsort(L)[np.searchsorted(np.cumsum(forward[np.argsort(L)]),.89)]]
    A=L<=r
    mass=forward[A].sum()
    assert .85<mass<1
    cost=-np.log2(Qw[:,A].sum(1)/mass)
    assert np.max(np.abs(cost-means))<=r+1e-10
    for slope in (-2.,0.,1.4):
        weights=2.**(slope*means)
        weights/=weights.sum()
        mix=weights@Qw
        center=-log2(weights@np.exp2(-means))
        assert abs(-log2(mix[A].sum()/mass)-center)<=r+1e-10
        fp=forward*A/mass
        lam=2.**(-center-r)*mass
        residual=(mix-lam*fp)/(1-lam)
        assert np.min(residual)>-1e-13
        close(residual.sum(),1)
        close(lam*fp+(1-lam)*residual,mix)
        close(abs(fp-forward).sum()/2,1-mass)
    print(f"Patterns and paths           {len(words)} x {len(paths)}   common acceptance {mass:.6f}")
    print("Mixtures and formation       3 mixtures, residual and both errors verified")

def coding(pi,P,J,i,s):
    # Exact calculation of random-code error, averaged over fresh codebooks.
    arrays=[pi,P]
    for _ in range(3):
        arrays=[np.kron(arrays[0],pi),np.kron(arrays[1],P)]
    prior,channel=arrays
    density=np.log2(channel/prior)
    for B,gamma in [(1,.32),(2,.4),(3,.16)]:
        hit=density>B+gamma
        q=prior@hit
        good=(prior[:,None]*channel*hit).sum(0)
        err=1-(good*(1-q)**(2**B-1)).sum()
        bound=1-good.sum()+2**(-gamma)
        assert err<=bound+1e-12
    for ceiling in (0.,1.,3.,5.,8.):
        n=8
        truncated=np.minimum(channel,2.**ceiling*prior)
        keep=truncated.sum(1)
        fail=(1-keep/2**ceiling)**int(np.ceil(n*2**ceiling))
        sim=(1-fail[:,None])*truncated/keep[:,None]+fail[:,None]*prior
        close(sim.sum(1),1)
        tv=abs(sim-channel).sum(1)/2
        assert np.all(tv<=2*(1-keep)+exp(-n/2)+1e-11)
        assert np.all(1-keep<=(channel*(density>ceiling)).sum(1)+1e-11)
    print("Coding and simulation       256 input words, 3 code tests and 5 rejection thresholds")

def binary_span(rows):
    vals={0}
    for r in rows:
        vals|={v^r for v in vals}
    return vals

def masks():
    first=[1,2,4]
    second=[3,5,7]
    payload=[6]
    for rows in [first,second]:
        assert 6 in binary_span(rows)
    def dot(u,v):
        return (u&v).bit_count()%2
    def obs(u,v):
        return [dot(u,i) for i in first]+[dot(v,i) for i in second]+[2*dot(u,6)+dot(v,6)]
    vals=np.array([obs(u,v) for u,v in product(range(8),repeat=2)])
    for k in (1,2):
        for sites in combinations(range(7),k):
            keys,counts=np.unique(vals[:,sites],axis=0,return_counts=True)
            assert len(keys)==2**(k+int(6 in sites)) and len(set(counts))==1
    for i in [0,3]:
        by_basis={}
        for v in vals:
            key=tuple(v[i:i+3])
            value=v[6]//2 if i==0 else v[6]%2
            assert by_basis.setdefault(key,value)==value
    print("Quantum mask labels         all 28 panels of size one or two and both decoding maps")

def quantum():
    bell=np.array([1.,0.,0.,1.])/np.sqrt(2)
    for t in (.05,.44,.98):
        rho=t*np.outer(bell,bell)+(1-t)*np.eye(4)/4
        lam=1+3*t
        close(np.linalg.eigvalsh(rho).max()*4,lam)
        for L in range(1,6):
            arr=np.kron(rho,np.eye(2**(L-1))/2**(L-1))
            shape=[2]*(2*(L+1))
            terms=[]
            for j in range(1,L+1):
                order=list(range(L+1))
                order[1],order[j]=order[j],order[1]
                ax=order+[a+L+1 for a in order]
                terms.append(arr.reshape(shape).transpose(ax).reshape(arr.shape))
            avg=sum(terms)/L
            spec=np.linalg.eigvalsh(avg)
            close(spec.sum(),1)
            D=L+1+np.sum(spec*np.log2(spec))
            assert -1e-10<=D<=log2(1+(lam-1)/L)+1e-10
    print("Convex splitting             15 entangled or mixed test cases")

def region():
    # Four qubits indexed by X, A, B and C. X is classical.
    rng=np.random.default_rng(20261219)
    for _ in range(15):
        rho=np.zeros((16,16),complex)
        for x in range(2):
            z=rng.normal(size=(8,5))+1j*rng.normal(size=(8,5))
            rho[8*x:8*(x+1),8*x:8*(x+1)]=z@z.conj().T
        rho/=np.trace(rho)
        def H(reg):
            keep=sorted(set(reg))
            other=[a for a in range(4) if a not in keep]
            axes=keep+other
            d=2**len(keep)
            arr=rho.reshape([2]*8).transpose(axes+[a+4 for a in axes])
            spec=np.linalg.eigvalsh(arr.reshape(d,16//d,d,16//d).trace(axis1=1,axis2=3))
            spec=spec[spec>1e-14]
            return -np.sum(spec*np.log2(spec))
        def vec(B):
            X=[0]
            AX=[0,1]
            co=H(X+B)-H(AX+B)
            return np.array([H(AX)+H(B)-H(AX+B),co,H(X)+H(B)-H(X+B)+co])
        dv=vec([2,3])-vec([2])
        close(dv[2],dv[0])
        assert min(dv)>-1e-9 and max(dv)<2+1e-9
    print("Dynamic region              15 flagged states, joint output increments agree")


def single_change(pi,P,J,i,s):
    # Theorem 7. Check the exact Bayes quantities by enumerating complete paths.
    # The second chain has persistent dependence. No two-step reset is needed.
    rng=np.random.default_rng(20261219)
    V0=np.arange(4)
    holding=.64*P+.36*np.eye(4)
    assert not np.allclose(holding@holding,pi[None,:])
    count=0
    best_gap=0.
    for F0 in (P,holding):
        close(pi@F0,pi)
        joint=pi[:,None]*F0
        reverse=joint.T/pi[:,None]
        for K in (reverse,np.broadcast_to(pi,F0.shape),.37*reverse+.63*F0):
            close(pi@K,pi)
            z=np.log2(K/F0)
            alt=pi[:,None]*K
            if K is reverse:
                close(z.T,np.log2(joint/joint.T))
                close((alt*z).sum(),(joint*np.log2(joint/joint.T)).sum())
            for T in (1,2,3,4,5,6):
                path=np.array(list(product(V0,repeat=T+1)))
                x,y=path[:,:-1],path[:,1:]
                F=pi[path[:,0]]*F0[x,y].prod(1)
                L=K[x,y]/F0[x,y]
                close(F.sum(),1)
                close(F@L,1)
                for j in range(T):
                    row=pi[path[:,0]].copy()
                    for k in range(T):
                        row*=(K if k==j else F0)[x[:,k],y[:,k]]
                    close(row,F*L[:,j])
                    for k in range(T):
                        pairs=np.bincount(4*x[:,k]+y[:,k],weights=row,minlength=16)
                        close(pairs.reshape(4,4),alt if k==j else joint)
                for weights in (np.ones(T),np.arange(1,T+1,dtype=float),
                                rng.uniform(.002,1,T)**4, np.array([1.]+[0.]*(T-1))):
                    w=weights/weights.sum()
                    weighted=L*w[None,:]
                    mix=weighted.sum(1)
                    V=.5*F@abs(mix-1)
                    A=F@weighted.max(1)
                    keep=w>0
                    pair_w=w[keep,None,None]*alt[None,:,:]
                    score=z[None,:,:]+np.log2(w[keep,None,None])
                    for gamma in (.18,.69,1.31,2.77,3.83,6.42):
                        tau=2**(-gamma)
                        low=pair_w[score>gamma].sum()-tau
                        high=pair_w[score>-gamma].sum()
                        assert low-1e-10<=V<=high+.5*tau**.5+1e-10
                        assert low-1e-10<=A<=high+tau+1e-10
                        truncated=np.where(weighted<=tau,weighted,0.)
                        pred=np.zeros_like(truncated)
                        for j in range(T):
                            # Compute the predictable conditional mass given X_{j-1}.
                            m=w[j]*K/F0
                            pred[:,j]=((m<=tau)*w[j]*K).sum(1)[x[:,j]]
                        D=truncated-pred
                        close(F@D,0.)
                        cov=D.T@(F[:,None]*D)
                        close(cov,np.diag(np.diag(cov)))
                        assert np.trace(cov)<=tau+1e-10
                        best_gap=max(best_gap,float(np.max(np.abs(cov-np.diag(np.diag(cov))))))
                        count+=1
    print(f"One changed transition       {count} weighted cases, including zero prior weights")
    print("Centered increments          off-diagonal moments below 1e-11")
    assert best_gap<1e-11

def horizons():
    # Finite instances of (14), using a product of the four-state example.
    # Counts of the 16 different pairs are reduced to a one-dimensional lattice
    # only in the fair version. The two independent bit mismatches give Z.
    # A previous coordinate is fresh fair, the other copies with noise p.
    # Reverse mismatch uses a disjoint pair, so it is an independent fair bit.
    from math import comb
    p=.1
    nblocks=320
    def binomial(r):
        return np.array([comb(nblocks,j)*r**j*(1-r)**(nblocks-j)
                         for j in range(nblocks+1)])
    weights=np.convolve(binomial(.5),binomial(p)[::-1])
    grid=np.arange(-nblocks,nblocks+1)*log2((1-p)/p)
    mu=(.5-p)*log2((1-p)/p)
    close(weights.sum(),1)
    close(weights@grid,nblocks*mu)
    gamma=20.
    bounds=[]
    for b in (220,600):
        floor=max(0.,weights[grid>b+gamma].sum()-2**(-gamma))
        ceiling=min(1.,weights[grid>b-gamma].sum()+.5*2**(-gamma/2))
        bounds.append((floor,ceiling))
        print(f"Uniform position 2^{b}       TV bounds [{floor:.6f}, {ceiling:.6f}]")
    assert bounds[0][0]>.99999 and bounds[1][1]<.00049

if __name__=="__main__":
    constants()
    m=model()
    paths(*m)
    coding(*m)
    masks()
    quantum()
    region()
    single_change(*m)
    horizons()
    print("All finite diagnostics passed.")
