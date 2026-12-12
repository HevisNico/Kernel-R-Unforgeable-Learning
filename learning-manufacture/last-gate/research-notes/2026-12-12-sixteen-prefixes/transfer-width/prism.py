"""Explicit satisfiable family. The construction metadata is for tests only."""
import random


def family(q=4,length=12,density=6,seed=631):
    if q<2 or q&(q-1) or length<6 or length%2 or density<2:
        raise ValueError("use a power of two, an even length >=6 and density >=2")
    rng=random.Random(seed)
    top=0
    def new():
        nonlocal top
        top+=1
        return top
    F=[]
    chosen=[]
    half=length//2
    rings=[[new() for _ in range(half)] for _ in range(2)]
    rungs=[new() for _ in range(half)]
    badvars=None
    def block(roots,wrong):
        sides=[[r]+[new() for _ in range(q-1)] for r in roots]
        for j in range(q):
            for k in range(q):
                v=[sides[0][j],sides[1][k],sides[2][j^k]]
                # Before scrambling the all-zero word is the hidden witness.
                # All rows have odd literal parity except the marked block.
                negatives={0,rng.choice((1,2))} if wrong else {rng.randrange(3)}
                F.append(tuple(-u if z in negatives else u for z,u in enumerate(v)))
                chosen.append(wrong)
        return [v for group in sides for v in group]
    for layer in range(2):
        for i in range(half):
            roots=[rings[layer][i-1],rings[layer][i],rungs[i]]
            wrong=layer==0 and i==0
            labels=block(roots,wrong)
            if wrong:
                badvars=labels
    # A padding block touches just one existing variable.
    for p,x in enumerate(badvars):
        for _ in range(density-(2 if p%q==0 else 1)):
            block([x,new(),new()],False)
    perm=list(range(1,top+1))
    rng.shuffle(perm)
    flip=rng.getrandbits(top)
    def scramble(l):
        x=perm[abs(l)-1]
        return -x if ((l<0)^bool(flip&(1<<(x-1)))) else x
    order=rng.sample(range(len(F)),len(F))
    return ([tuple(scramble(l) for l in rng.sample(F[j],3)) for j in order],
            flip,{i for i,j in enumerate(order) if chosen[j]})
