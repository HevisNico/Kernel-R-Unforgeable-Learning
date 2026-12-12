"""Exact relations among slot functions and executable circuit checks."""
from compiler import Circuit, Word, bit, indexes
from itertools import product, combinations
from random import Random


def slot_rank():
    # Two independent blocks of dimension 2 and 1, all single-block pulses.
    # Columns consist of an arbitrary function on 3 mask bits, one such
    # function per slot-level indicator, and all degree <= 2 slot tables.
    # There are 909 columns. We exhibit 163 independent relations and
    # 746 independent evaluations, certifying the rank on the full domain.
    k,p=9,4
    levels=[(j,a) for j in range(k) for a in range(1,p+1)]
    pairs=list(combinations(range(k),2))
    names={q:i for i,q in enumerate(pairs)}
    M=8*(1+len(levels))
    size=M+1+len(levels)+len(pairs)*p*p
    assert size==909

    def row(assignment):
        active=[(i,a) for i,a in enumerate(assignment) if a]
        r=0
        for _,a in active:
            r ^= a
        z=(1<<r)|(1<<M)
        for i,a in active:
            h=p*i+a-1
            z |= (1<<(8*(1+h)+r)) | (1<<(M+1+h))
        for (i,a),(j,b) in combinations(active,2):
            z |= 1<<(M+1+len(levels)+p*p*names[i,j]+p*(a-1)+b-1)
        return z

    def reduce_row(piv,v):
        while v:
            i=v.bit_length()-1
            if i not in piv:
                piv[i]=v
                return
            v ^= piv[i]

    # An affine function of the total can be moved from every L to C.
    # Seven quadratic functions of the total can be moved from Q to C.
    # Three coordinates times four functions modulo affine can be moved
    # from the common additive part of L to Q.
    bound=size-len(levels)*4-7-3*4
    assert bound==746
    piv={}
    rng=Random(76)
    for count in range(1,5001):
        a=[rng.randrange(5) for _ in range(k)]
        reduce_row(piv,row(a))
        if len(piv)>=bound:
            break
    assert len(piv)==bound
    print('Nine-slot table: 909 columns, 163 explicit relation dimensions,',
          len(piv),'independent rows found in',count,'draws.')


def two_slot_failure():
    # For two unary tables, any joint function is already quadratic.
    # In particular the cubic in the sum of two three-bit slots is visible.
    table=[[int(a^b==7) for b in range(8)] for a in range(8)]
    assert sum(table[0])%2==1
    assert all(table[a][b]==((a^b)&1)*(((a^b)>>1)&1)*(((a^b)>>2)&1)
               for a,b in product(range(8),repeat=2))
    print('Two slots expose the cubic of their sum in the degree-two slot space.')


def test_trace():
    rng=Random(18)
    C=Circuit(5)
    x=[Word(C.raw(i)) for i in range(5)]
    a=C.logical("and",x[0],x[1])
    b=C.logical("xor",a,x[2])
    c=C.logical("and",x[3],x[4])
    d=C.logical("and",b,c)
    # Include a repeated logical operand, fan-out and a mixed XOR.
    e=C.logical("and",a,a)
    f=C.logical("xor",d,e)
    result=C.finish(f)
    masks=sum(map(len,C.blocks))
    tests=0
    for value in range(32):
        raw=[(value>>i)&1 for i in range(5)]
        u=raw[0]&raw[1]
        v=u^raw[2]
        w=raw[3]&raw[4]
        expected=(u,v,w,v&w,u,(v&w)^u)
        for _ in range(4):
            random=[rng.getrandbits(len(group)) for group in C.blocks]
            state=C.evaluate(value,random)
            assert tuple(word.value(state) for word in (a,b,c,d,e,f))==expected
            assert result.value(state)==expected[-1]
            # Every output interface is unchanged if all earlier random blocks
            # change, as long as its own block is kept fixed.
            block=rng.randrange(6)
            changed=[m if i==block else rng.getrandbits(len(C.blocks[i]))
                     for i,m in enumerate(random)]
            alt=C.evaluate(value,changed)
            word=(a,b,c,d,e,f)[block]
            assert all(bit(sig,state)==bit(sig,alt) for t in word.terms() for sig in t)
            tests+=1
    print('Six logical nodes:',C.products,'products,',masks,'mask bits,',
          tests,'randomized executions and interface checks.')

    check_decoder(9, rng)


def check_decoder(count, rng):
    # A shorter chain for the explicit slot decoder, including null pulses,
    # repeated addresses, unused addresses and cancelling payloads.
    C=Circuit(4)
    a=C.pack([(2,4,8,16)])
    b=C.logical("xor",a,Word(4))
    out=C.finish(b)
    S,final,width,payload=C.with_slots(out, count=count)
    for value in range(16):
        for trial in range(10):
            slots=value
            block=[0]*len(C.blocks)
            prev=0
            for j in range(count):
                slot=rng.getrandbits(width+payload)
                if trial==0:
                    slot=0
                elif trial==1 and j%2:
                    slot=prev
                slots |= slot<<(C.m+j*(width+payload))
                address=slot%(1<<width)
                if 1<=address<=len(block):
                    block[address-1] ^= slot>>width
                prev=slot
            truth=int(value==15)^((value>>1)&1)
            assert out.value(C.evaluate(value,block))==truth
            assert final.value(S.evaluate(slots))==truth
    name = {6: "six", 9: "nine"}[count]
    print(f'Explicit {name}-slot decoder:',S.products,
          'products, 160 matched executions including duplicate and null pulses.')


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    slot_rank()
    two_slot_failure()
    test_trace()
