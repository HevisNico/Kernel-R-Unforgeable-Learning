"""Finite examples for the supplement. Run with Python 3.10+ and NumPy."""
from itertools import product
from math import comb, exp, log2, pi, sqrt, sin
from fractions import Fraction as F
import numpy as np
from check import close, require, gamma, h, kl, qlaw, paths, difference


def embedding():
    print("A   Half-step specialization of Baake, Baake and Sumner, Example 3.18")
    C = np.roll(np.eye(3), 1, axis=1)
    # Uniformization, the Poisson series for the matrix exponential.
    x = pi/sqrt(3)
    term = exp(-x)*np.eye(3)
    P = term.copy()
    for i in range(1, 50):
        term = (term@C)*(x/i)
        P += term
    close(P.sum(1), np.ones(3))
    for j in range(1, 7):
        H = np.linalg.matrix_power(P, j)
        close(H[0, 1]-H[0, 2], 2/sqrt(3)*exp(-sqrt(3)*j*pi/2)*sin(j*pi/2))
        if j%2 == 0:
            close(H, H.T)
        else:
            require(abs(H[0, 1]-H[0, 2]) > 1e-10)
    print("    even powers reversible and odd powers irreversible through j=6")


def latent_rules():
    print("B   Posterior update on four latent bits, two copies per bit")
    # Two copies are enough for the finite algebra. The asymptotic proof
    # uses odd lengths to avoid ties in the majority exponent.
    p, beta = .18, .07
    one = qlaw(2, [0], p)
    G0 = np.stack((one, one[::-1]))
    G = np.kron(np.kron(G0, G0), np.kron(G0, G0))
    prior = np.full(16, 1/16)
    mu = prior@G
    post = (G.T/16)/mu[:, None]
    e = (G0@(G0.T/G0.sum(0)[:, None]))[0, 1]
    a, b = np.arange(16)//4, np.arange(16)%4
    def latent(v, z):
        q = qlaw(2, [0,3], z)
        return q[b[:, None]^a]*q[a[:, None]^b^v]
    K = latent(1, beta)
    H = G@post
    close(H@K, K@H)
    P = post@K@G
    rev = post@K.T@G
    close(mu@P, mu)
    close(mu[:, None]*rev, (mu[:, None]*P).T)
    require(np.max(np.abs(P-rev)) > 1e-5)
    close(P@P, rev@rev)
    for j in (1, 3, 5, 7):
        al = (1-(1-2*beta)**j*(1-2*e)**(j-1))/2
        L = latent(1, al)
        if j%4 == 3:
            L = L.T
        J = mu[:, None]*np.linalg.matrix_power(P, j)
        close(J, G.T@L@G/16)
        R0, R1 = G0.T@G0/2, G0.T@G0[::-1]/2
        f0, f1 = (1-al)*R0+al*R1, (1-al)*R1+al*R0
        D = kl(f0, f1)
        require(kl(J, J.T) <= 2*D+1e-11)
        print("    lag %d   finite density %.9f   upper bound %.9f" %
              (j, kl(J, J.T)/8, 2*D/8))


def interlaced():
    print("C   Interlaced pairs of signs, 1 to 7 external transitions")
    for e, beta in [(.03,.11),(.32,.23),(.13,.41)]:
        s, r = 1-2*e, 1-2*beta
        kap = r*(1+s)/(1+s*r*r)
        a,b = np.arange(4)//2, np.arange(4)%2
        inside = np.where(a==b,1-e,e)
        pi0 = inside/2
        T = np.where(b[:,None]==a,1-beta,beta)*inside
        close(pi0@T,pi0)
        vals=[]
        for j in range(1,8):
            P = paths(T, pi0, j)
            vals.append(difference(P,np.outer(P.sum(1),P.sum(0))))
        require(max(vals) <= kap+1e-10)
        for x,y in product((-1,1), repeat=2):
            def trans(u,v,c):
                return (1+c*u*v)/2
            weights = [(i, trans(x,i,r)*trans(i,j,s)*trans(j,y,r))
                       for i,j in product((-1,1), repeat=2)]
            close(sum(i*w for i,w in weights)/sum(w for _,w in weights),
                  (r*x+r*s*y)/(1+s*r*r*x*y))
        print("    max rho %.9f   kappa %.9f" % (max(vals),kap))


def profile():
    print("D   Limits in E1, theta=1, p=.10")
    p=.1
    print("    lag   affine       repetition")
    for j in (1,2,3,4,5,9):
        affine=gamma((1-.8**j)/2) if j%2 else 0
        other=gamma(p) if j==1 else (-.25*log2(4*p*(1-p)) if j%2 else 0)
        print("    %3d   %.8f   %.8f" % (j,affine,other))
    # Compute D_j/(2l) in E1 from weight-pair probabilities with logarithms.
    # This is the coefficient approached as the mask dimension fraction vanishes.
    print("    coefficients from exact block tables (floating point)")
    from math import log
    for l in [3,11,51,151,401]:
        i=np.arange(l+1)
        counts=np.array([log(comb(l,k)) for k in range(l+1)])
        f=counts+i*log(p)+(l-i)*log(1-p)
        f1=f[::-1]
        e=np.exp(f+f1-np.logaddexp(f,f1)).sum()
        err=np.exp(f[l//2+1:]).sum()
        require(.999999*err<=e<=2.00001*err)
        a=np.logaddexp(f[:,None]+f,f1[:,None]+f1)-log(2)
        b=a[:,::-1]
        vals=[]
        for j in [1,3,5]:
            # Stable composition of independent flips.
            lb=-log(2)*l*(1+2*log2((1-p)/p))
            la=lb
            if j>1:
                al=0.
                for prob in [exp(lb)]*j+[e]*(j-1):
                    al=al+prob-2*al*prob
                la=log(al)
            la0=np.log1p(-exp(la))
            f0=np.logaddexp(a+la0,b+la)
            f1=np.logaddexp(a+la,b+la0)
            close(np.exp(f0).sum(),1.)
            vals.append((np.exp(f0)*(f0-f1)).sum()/log(2)/(2*l))
        print("    l=%3d   j=1,3,5   %.8f   %.8f   %.8f"% (l,*vals))
    require(vals[2]>.35 and vals[0]>1.19)


def cost(p,q):
    z=(q-p)/(1-2*p)
    lo, hi=0.,log2((1-p)/p)
    for _ in range(90):
        b=(hi+lo)/2
        a=2**b
        if (1-z)*p*a/(1-p+p*a)+z*(1-p)*a/(p+(1-p)*a)>.5:
            hi=b
        else:
            lo=b
    return b, 1+b/2-(1-z)*log2(1-p+p*a)-z*log2(p+(1-p)*a)


def shells():
    print("E   Fixed-weight lower bounds at maximal memory, theta=1")
    q=.1100278644383596
    for p in [.01,.05,.1]:
        b,L=cost(p,q)
        lower=L-h(q)
        upper=gamma(p)+h(p)-h(q)
        require(gamma(q)<lower<upper)
        close(cost(p,p)[1]-h(p),gamma(p))
        print("    p=%.2f    %.8f <= x_max <= %.8f" % (p,lower,upper))
    # Exhaust all preliminary and final noise patterns in small blocks.
    count=0
    for p in [F(1,100),F(1,20),F(1,10)]:
        for l in range(2,9):
            b,_=cost(float(p),q)
            for k in range(0,l//2+1):
                centers=[v for v in range(2**l) if v.bit_count()==k]
                weights=[p**j*(1-p)**(l-j) for j in range(l+1)]
                masses=[]
                z=k/l
                lam=(1-z)*log2(1-float(p)+float(p)*2**b)+z*log2(float(p)+(1-float(p))*2**b)
                for x in range(2**l):
                    v=sum(weights[(x^c).bit_count()] for c in centers)/len(centers)
                    masses.append(v)
                    t=x.bit_count()/l
                    require(-log2(v)/l+1e-10 >= 1+b/2-lam-(2+b)*abs(t-.5)-log2(l+1)/l)
                    count+=1
                require(sum(masses)==1)
                for j in range(l+1):
                    require(len({v for x,v in enumerate(masses) if x.bit_count()==j})==1)
    print("    %d word likelihood bounds with rational input masses passed"%count)


if __name__=="__main__":
    embedding()
    latent_rules()
    interlaced()
    profile()
    shells()
    print("All supplement diagnostics passed.")
