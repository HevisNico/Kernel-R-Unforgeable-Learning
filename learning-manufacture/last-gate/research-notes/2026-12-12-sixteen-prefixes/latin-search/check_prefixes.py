"""Common-layout prefix tests. The graph translation itself never reads a witness."""
from itertools import product
from colour_arrays import build, decode, power2, verifies, separation


def graph(F,variables):
    # 0=true, 1=false, 2=base, 3=universal
    r=4
    E=[(0,1),(1,2),(2,0)]
    def pair():
        nonlocal r
        a=r
        r+=2
        E.extend([(a,a+1),(a,2),(a+1,2)])
        return a
    literal={}
    for i in range(1,variables+1):
        a=pair()
        literal[i],literal[-i]=a,a+1
    def nae(x,y,z):
        nonlocal r
        a,b,c=r,r+1,r+2
        r+=3
        E.extend([(a,b),(a,c),(b,c),(a,x),(b,y),(c,z)])
    for a,b,c in F:
        h=pair()
        nae(literal[a],literal[b],h)
        nae(h+1,literal[c],1)
    E.extend((3,v) for v in range(r) if v!=3)
    pins=[(literal[i],b) for i in range(1,variables+1) for b in (0,1)]
    # For bit b=1 choose the edge to false. For b=0 choose the edge to true.
    assert len({tuple(sorted(e)) for e in E+pins})==len(E)+len(pins)
    return r,E,pins


def activate(A,info,first,selection):
    """Update a reserved suffix of graph edges in place and keep incidence fixed."""
    L=info["L"]
    for j,on in enumerate(selection,first):
        u,v=info["edges"][j]
        i=2+j
        for y in ((2*u+1)*2*L, ((2*v+1)*2*L)^i):
            z,p,q=A[i][y]
            assert q==1
            A[i][y]=(z,int(on),q)


def prefix_recipe(F,variables,prefix):
    """Compact instructions. Avoid materializing the full quadratic table."""
    r,edges,slots=graph(F,variables)
    if len(prefix)>variables or not all(b in (0,1) for b in prefix):
        raise ValueError("invalid prefix")
    t=power2(2+len(edges)+len(slots))
    B=power2(2*r+4)
    L=4*t
    active=set()
    for i,b in enumerate(prefix):
        a,c=sorted(slots[2*i+b])
        control=2+len(edges)+2*i+b
        for y in ((2*a+1)*2*L, ((2*c+1)*2*L)^control):
            active.add((control,y))
    return (r,edges+slots,len(edges),t,B,8*B*t),active


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    # Full arrays for two optional edges, using a small graph.
    A,info=build(3,[(0,1),(2,0),(2,1)])
    total=0
    base=[row.copy() for row in A]
    for b in (0,1):
        activate(A,info,1,[1-b,b])
        assert separation(A)==2*info["t"]
        if b==0:
            previous=[row.copy() for row in A]
        else:
            assert sum(a!=c for row,old in zip(A,previous) for a,c in zip(row,old))==4
        assert all((a[0],a[2])==(c[0],c[2])
                   for row,old in zip(A,base) for a,c in zip(row,old))
        for cols in product(range(4),repeat=3):
            # Extend actual edges then put the controls back in the reserved slots.
            if cols[0]==cols[1] or cols[2]==cols[b]:
                continue
            x=[0]*info["n"]
            x[0]=1
            x[2]=(cols[0]^cols[1])&1
            x[3+b]=(cols[b]^cols[2])&1
            y=[0]*info["n"]
            for j in range(len(y)):
                k=j//(2*info["L"])
                if k//2<3:
                    y[j]=(cols[k//2]>>(k%2))&1
            word=x,y,y.copy()
            assert verifies(A,word) and decode(info,word)==list(cols)
            total+=1
    print("Common layout, four sign changes, full completions checked:",total)
    del A,base,previous
    def tri(a,b,c):
        return any(len({x,y,z})==3 and x!=a and y!=b and z!=c
                   for x,y,z in product(range(3),repeat=3))
    ok={bits:any(tri(a,b,h) and tri(1-h,c,0) for h in (0,1))
        for bits in product((0,1),repeat=3) for a,b,c in [bits]}
    assert all(good==any(bits) for bits,good in ok.items())
    # Same 16 clauses used at the top of PR 63's abstention note.
    F=[(i,5*a,6*b) for i in range(1,5) for a,b in product((-1,1),repeat=2)]
    r,E,slots=graph(F,6)
    assert r==144 and len(slots)==12
    recipes=[prefix_recipe(F,6,p) for p in product((0,1),repeat=4)]
    assert all(layout==recipes[0][0] and len(mask)==8 for layout,mask in recipes)
    for i,(_,a) in enumerate(recipes):
        for j,(_,b) in enumerate(recipes):
            assert len(a^b)==4*(i^j).bit_count()
    print("All 256 ordered recipe pairs checked. Array order:", recipes[0][0][-1])
    live=set()
    for word in product((0,1),repeat=6):
        def read(x):
            return word[abs(x)-1]^int(x<0)
        if all(ok[tuple(map(read,c))] for c in F):
            live.add(word[:4])
    assert live=={(1,1,1,1)}
    print("All 8 triple values matched the graph gadget.")
    print("16-clause example at the graph level: 64 source words, 144 vertices, only prefix 1111.")
    print("Prefix checks passed.")


if __name__=="__main__":
    main()
