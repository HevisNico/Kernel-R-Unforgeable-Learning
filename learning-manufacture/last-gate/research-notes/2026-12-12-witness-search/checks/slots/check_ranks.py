"""Quadratic rank over all independent masks via algebraic normal forms.

A squarefree monomial is the integer whose set bits are its variables.
Full and restricted ranks are exact even for a trace with 164 mask bits.
"""
from functools import reduce
from itertools import combinations_with_replacement
from operator import xor
from compiler import Circuit, Word, indexes


def times(x,y):
    result=set()
    for a in x:
        for b in y:
            c=a|b
            if c in result:
                result.remove(c)
            else:
                result.add(c)
    return result


def affine(wires, signal):
    return reduce(xor,(wires[i] for i in indexes(signal)),set())


def symbolic(C,old,num):
    w=[{0}]
    for op in C.ops[1:]:
        if op[0]=='x':
            w.append(old[op[1]])
        elif op[0]=='mask':
            w.append({1<<num})
            num+=1
        else:
            w.append(times(affine(w,op[1]),affine(w,op[2])))
    return w


def read(w,out):
    r=set()
    for term in out.terms():
        v={0}
        for t in term:
            v=times(v,affine(w,t))
        r ^= v
    return r


class Rank:
    def __init__(self):
        self.piv={}
    def add(self,col):
        while col:
            k=max(col)
            if k not in self.piv:
                self.piv[k]=col
                break
            col ^= self.piv[k]
    def __len__(self):
        return len(self.piv)


def rank(w,n,degree):
    # On a downset of the Boolean cube, surviving squarefree monomials
    # are a basis. Remove the terms involving more than degree old bits.
    allp,neg=Rank(),Rank()
    for a,b in combinations_with_replacement(w,2):
        col=times(a,b)
        neg.add({m for m in col if (m & ((1<<n)-1)).bit_count()<=degree})
        allp.add(col)
    return len(neg),len(allp)


def local():
    for name in ('four','cycle','cross','unsafe'):
        n=4 if name in ('four','unsafe') else 6
        C=Circuit(n)
        C.start_block()
        v=list(map(C.raw,range(n)))
        old=[{1<<j} for j in range(n)]
        if name=='four':
            terms=C.four(*v)
            target={15}
        elif name=='cycle':
            d,pairs=C.reduce_pairs(list(zip(v[::2],v[1::2])))
            terms=[(d,),*pairs]
            target={3,12,48}
        elif name=='cross':
            tri,pairs=C.reduce_triples([v[:3],v[3:]])
            terms=[tri,*pairs]
            target={7,56}
        else:
            d,r,s=C.pair(*v[:2])
            # Revealing the two matching ports together as a product wire
            # makes ab linear and abc visible as a quadratic.
            h=C.times(r,s)
            terms=[(d^h,v[2],v[3])]
            target={15}
        w=symbolic(C,old,n)
        actual=set()
        for term in terms:
            actual ^= reduce(times,(affine(w,k) for k in term),{0})
        assert actual==target
        before=rank(w,n,2)
        print(name, 'negative and full quadratic ranks',before)
        assert (before[0]<before[1]) == (name=='unsafe')


def example():
    # The 16-point graph in PR 61, with extra observation bd.
    C=Circuit(5)
    code=C.pack([tuple(C.raw(i) for i in range(4))])
    prefix=C.products
    out=C.finish(code)
    old=[{1},{2},{4},{8},{3,12}]
    w=symbolic(C,old,4)
    assert read(w,out)=={15}
    extra=[{10}]
    raw=rank(w[:6]+extra,4,3)
    broken=rank(w[:6]+extra+[{5}],4,3)
    assert raw==(15,15) and broken==(15,16)
    print('PR 61 graph with bd: raw',raw,'and naive ac prefix',broken)
    pre=rank(w[:-1]+extra,4,3)
    post=rank(w+extra,4,3)
    assert pre[0]==pre[1] and post[0]<post[1]
    print('Compiled graph with bd:',prefix,'prefix products,',
          sum(map(len,C.blocks)),'mask bits. Before',pre,'after',post)
    print('Final readout is exactly abcd, by symbolic cancellation of every mask term.')


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    local()
    example()
