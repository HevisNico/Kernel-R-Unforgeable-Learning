"""Small vision transformer with explicit backward pass and decoupled AdamW.
Leading dimension R = independent trajectories, NOT part of the batch.
"""
import numpy as np

D,H,F,T = 16,2,32,4

def init(rng):
    def weight(a,b):
        return rng.normal(0,np.sqrt(2/(a+b)),(1,a,b))
    return dict(patch=weight(16,D),pos=rng.normal(0,.15,(1,T,D)),
                qkv=weight(D,3*D),out=weight(D,D),up=weight(D,F),
                down=weight(F,D),read=weight(T*D,10),bias=np.zeros((1,1,10)))

def norm(x):
    z=x-x.mean(-1,keepdims=True)
    a=1/np.sqrt((z*z).mean(-1,keepdims=True)+1e-5)
    y=z*a
    def backward(g):
        return a*(g-g.mean(-1,keepdims=True)-y*(y*g).mean(-1,keepdims=True))
    return y,backward

def softmax(z):
    p=np.exp(z-z.max(axis=-1,keepdims=True))
    return p/p.sum(axis=-1,keepdims=True)

def tr(x):
    return x.swapaxes(-1,-2)

def model(p,x,y=None,mask=None,divisor=None):
    """x [R,B,4,16]; y [R,B,10]. Gradients of weighted CE, divided before Adam."""
    r,b=x.shape[:2]
    u=x.reshape(r,b*T,16)
    a=(u@p['patch']).reshape(r,b,T,D)+p['pos'][:,None,:,:]
    a=a.reshape(r,b*T,D)
    z,bn1=norm(a)
    q,k,v=(z@p['qkv']).reshape(r,b,T,3,H,D//H).transpose(3,0,1,4,2,5)
    scale=(D//H)**(-.5)
    att=softmax((q@tr(k))*scale)
    mix=(att@v).transpose(0,1,3,2,4).reshape(r,b*T,D)
    h=a+mix@p['out']
    w,bn2=norm(h)
    t=w@p['up']
    sigmoid=1/(1+np.exp(-t))
    mlp=t*sigmoid
    f,bn3=norm(h+mlp@p['down'])
    flat=f.reshape(r,b,T*D)
    probs=softmax(flat@p['read']+p['bias'])
    if y is None:
        return probs
    dy=probs-y
    if mask is not None:
        dy=dy*mask[...,None]
    dy=dy/(b if divisor is None else divisor)
    g={'read':tr(flat)@dy,'bias':dy.sum(axis=1,keepdims=True)}
    df=bn3((dy@tr(p['read'])).reshape(r,b*T,D))
    g['down']=tr(mlp)@df
    dt=(df@tr(p['down']))*(sigmoid+mlp*(1-sigmoid))
    g['up']=tr(w)@dt
    dh=df+bn2(dt@tr(p['up']))
    g['out']=tr(mix)@dh
    dm=(dh@tr(p['out'])).reshape(r,b,T,H,D//H).transpose(0,1,3,2,4)
    dv=tr(att)@dm
    da=dm@tr(v)
    ds=(da-(da*att).sum(-1,keepdims=True))*att*scale
    dq,dk=ds@k,tr(ds)@q
    dqkv=np.stack((dq,dk,dv),axis=2).transpose(0,1,4,2,3,5).reshape(r,b*T,3*D)
    g['qkv']=tr(z)@dqkv
    du=dh+bn1(dqkv@tr(p['qkv']))
    g['patch']=tr(u)@du
    g['pos']=du.reshape(r,b,T,D).sum(axis=1)
    return probs,g

def zero(p):
    return {k:np.zeros_like(v) for k,v in p.items()}

def step(state,grads,rate,i):
    """i starts at 1. State is (parameters, 1st moment, 2nd moment)."""
    p,m,v=state
    c1,c2=1-.9**i,1-.999**i
    for name in p:
        g=grads[name]
        m[name]=.9*m[name]+.1*g
        v[name]=.999*v[name]+.001*g*g
        update=(m[name]/c1)/(np.sqrt(v[name]/c2)+1e-8)
        p[name]=(1-rate*.01)*p[name]-rate*update

def fresh(p):
    return p.copy(),zero(p),zero(p)
