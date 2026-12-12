"""Exhaustive, exact checks of signed lifts over the binary field."""
from itertools import product
from compiler import Circuit, Word, bit, indexes


def raw_moments(u,v,r,s):
    return sum(1 << k for k in range(16)
               if k & ~(u | v<<1 | r<<2 | s<<3)==0)


def invert_moments(moments):
    """Each prescribed moment at S contributes every assignment supported on S."""
    points = 0
    for m in indexes(moments):
        points ^= sum(1<<j for j in range(16) if j & ~m==0)
    return list(indexes(points))


def projection(a0,b0,mask0,a,b):
    u0,v0,r0,s0 = [(mask0>>i)&1 for i in range(4)]
    q0,g0,h0 = (b0^v0)&u0, (u0^r0)&v0, (v0^s0)&r0
    u = a^a0^u0
    uv = (u & b)^q0
    rv = uv^g0
    rs = rv^h0
    code = raw_moments(u0,v0,r0,s0)
    for k,value in [(1,u),(3,uv),(6,rv),(12,rs)]:
        code = (code & ~(1<<k)) | value<<k
    answer = invert_moments(code)
    assert len(answer)%2==1
    assert (a,b)!=(a0,b0) or answer==[mask0]
    return answer


def square(z):
    """Bit-pack all ordered products. Ample stride for all the local tests."""
    assert z.bit_length() <= 32
    return sum(z << (32*i) for i in indexes(z))


def check_one():
    C=Circuit(2)
    C.start_block()
    d,r,s=C.pair(C.raw(0),C.raw(1))
    X=list(product(range(2),repeat=2))
    table={}
    for mask0 in range(16):
        for a0,b0 in X:
            linear=0
            for a,b in X:
                pts=projection(a0,b0,mask0,a,b)
                table[a0,b0,mask0,a,b]=pts
                value=0
                for m in pts:
                    z=C.evaluate(a+2*b,[m])
                    assert bit(d,z) ^ (bit(r,z)&bit(s,z)) == (a&b)
                    value ^= z
                assert bit(r,value)==(mask0>>2)&1 and bit(s,value)==(mask0>>3)&1
                linear ^= value
            assert linear==0
    print('Pair lift: 64 target states, 256 signed distributions, affine means verified.')
    return table


def check_triple(table):
    C=Circuit(3)
    C.start_block()
    tri, correction = C.reduce_triples([(2,4,8)])
    word=Word(0,tuple(correction),tri)
    material={}
    for x in range(8):
        for m in range(256):
            z=C.evaluate(x,[m])
            assert word.value(z)==int(x==7)
            y=sum(bit(t,z)<<i for i,t in enumerate(tri))
            material[x,m]=(z,square(z),y,square(y))
    comparisons=0
    for x0 in range(8):
        a0,b0,c0 = (x0>>i & 1 for i in range(3))
        for m0 in range(256):
            first0,second0=m0%16,m0>>4
            s0=first0>>3
            lin=[0]*4
            mask2=[0]*4
            all2=0
            for x in range(8):
                a,b,c = (x>>i & 1 for i in range(3))
                z,zz,y,yy=0,0,0,0
                for i in table[a0,b0,first0,a,b]:
                    for j in table[s0,c0,second0,i>>3,c]:
                        u,v,w,t=material[x,i+16*j]
                        z^=u
                        zz^=v
                        y^=w
                        yy^=t
                assert y==material[x0,m0][2]
                if x0==x:
                    assert (z,zz,y,yy)==material[x,m0]
                for h in range(4):
                    # On the three-cube degree <=1 annihilates all affine tests.
                    if h==3 or x>>h & 1:
                        lin[h]^=z
                        mask2[h]^=yy
                all2 ^= zz
                comparisons+=1
            assert not any(lin) and not any(mask2) and not all2
    print('Triple unit: 2,048 target states,',comparisons,
          'source/target comparisons. All second moments and port bounds verified.')


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check_triple(check_one())
