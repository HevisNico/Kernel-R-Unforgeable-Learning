"""Small public challenge grids. Planted-answer controls are deliberate."""
from fractions import Fraction
from itertools import product

from coherence import decode, read_table, soft_scores
from field import Field


def trit(r,w):
    return (sum(a*b for a,b in zip(r[:-1],w,strict=True))+r[-1]) % 3


def origins(a,b):
    return (a+b) % 3,(b-a) % 3


def score(f, table, word):
    hits = 0
    for x,block in enumerate(table):
        y = f.evaluate(word,x)
        v = [(f.dot[t][y]+z)%3 for t in f.ids for z in range(3)]
        for i,j,side,c,bit in block:
            hits += ((origins(v[i],v[j])[side] == c) == bit)
    return Fraction(hits,9*f.q**3)


def controls(w,d):
    def moving(r,s):
        a,b = trit(r,w),trit(s,w)
        side = int(a == b)
        value = origins(a,b)[side]
        # Choose the true indicator on one class, otherwise exclude a colour.
        if (a+b)%3 == 0:
            return side,value,1
        return side,(value+1)%3,0

    def noisy(r,s):
        a,b = trit(r,w),trit(s,w)
        # On one third of the calls inject the planted answer, otherwise guess.
        return 0,(a+b+1)%3 if a == 0 else 0,0

    def pair(r,s):
        u = origins(trit(r,w),trit(s,w))
        v = origins(trit(r,d),trit(s,d))
        side = int(u[0] == v[0])
        return side,next(i for i in range(3) if i not in (u[side],v[side])),0

    return moving,noisy,pair


def show(f,n,select,threshold):
    grid = read_table(f,n,select)
    sc = lambda w: score(f,grid,w)
    base,A,energy,used = soft_scores(f,grid)
    truth = set()
    for word in product(range(2),repeat=n):
        got = sc(word)
        bound = base + sum(A[x,f.evaluate(word,x)] for x in f.ids)/f.q
        assert got <= bound
        if got >= threshold:
            truth.add(word)
    print(f'{select.__name__}: {len(truth)} qualifying, base {base}, energy {energy}, {used} addresses')
    answers,report = decode(f,n,grid,threshold,lambda _: True,sc,scales=(3,6,9,12,15,18,24))
    assert truth == answers
    print('  words',sorted(''.join(map(str,w)) for w in answers),'cost',report['cost'],
          'degree',report['D'],'scale',report['scale'],'binary roots',report['binary_roots'])
    assert not decode(f,n,grid,threshold,lambda _: False,sc,scales=(3,6,9,12,15,18,24))[0]
    return answers


def test():
    f=Field(3)
    w=(1,0,1,1,0)
    d=(0,1,1,0,1)
    n=len(w)
    for x,t,z in product(f.ids,f.ids,range(3)):
        for v in (w,d):
            assert trit(f.vector(n,x,t,z),v)==(f.dot[t][f.evaluate(v,x)]+z)%3
    moving,noisy,pair=controls(w,d)
    print('Shared outer sample, q =',f.q,'pairs =',9*f.q**3)
    assert w in show(f,n,moving,Fraction(1))
    assert {w,d} <= show(f,n,pair,Fraction(1))
    assert w in show(f,n,noisy,Fraction(7,9))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    test()
