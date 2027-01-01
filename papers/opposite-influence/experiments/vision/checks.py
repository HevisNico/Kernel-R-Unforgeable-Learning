"""Finite differences, scalar optimizer reference, distinct permutations."""
import numpy as np
from vit import init,model,step,fresh

def check():
    rng=np.random.default_rng(12817)
    p=init(rng)
    x=rng.normal(size=(1,7,4,16))
    y=np.eye(10)[rng.integers(10,size=(1,7))]
    mask=np.array([[1,1,1,0,1,0,1]],dtype=float)
    _,g=model(p,x,y,mask,divisor=8)
    def loss(a):
        return -(mask[...,None]*y*np.log(model(a,x))).sum()/8
    for n in p:
        errors=[]
        for _ in range(10):
            d=rng.standard_normal(p[n].shape)
            d/=np.linalg.norm(d)
            h=1e-5
            fd=(loss({**p,n:p[n]+h*d})-loss({**p,n:p[n]-h*d}))/(2*h)
            ana=np.sum(d*g[n])
            errors.append(abs(fd-ana))
        print('gradient',n,'max abs',max(errors))
        assert max(errors)<1.e-7
    # Compare against a literal Python scalar recursion with independent data.
    from math import sqrt
    state=fresh(dict(x=np.array([.32])))
    w,m,v=.32,0.,0.
    for i,grad in enumerate([.21,-.37,0.,.61],1):
        m=.9*m+(1-.9)*grad
        v=.999*v+(1-.999)*grad**2
        w=w-.002*(m/(1-.9**i)/(sqrt(v/(1-.999**i))+1.e-8)+.01*w)
        step(state,{'x':np.array([grad])},.002,i)
        np.testing.assert_allclose([s['x'][0] for s in state],[w,m,v],rtol=0,atol=1.e-14)
    print('AdamW OK')
    many={k:np.repeat(v,3,axis=0) for k,v in p.items()}
    xx=rng.normal(size=(3,7,4,16))
    yy=np.eye(10)[rng.integers(10,size=(3,7))]
    z,gg=model(many,xx,yy)
    for i in range(3):
        zi,gi=model(p,xx[i:i+1],yy[i:i+1])
        np.testing.assert_allclose(zi[0],z[i],rtol=0,atol=1e-13)
        for k in p:
            np.testing.assert_allclose(gi[k][0],gg[k][i],rtol=0,atol=1e-13)
    print('separate trajectories OK')

if __name__=='__main__':
    check()
