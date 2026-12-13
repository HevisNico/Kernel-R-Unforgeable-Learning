"""Test the grouped decoder against independent agreement counts."""
from fractions import Fraction as F
from itertools import product
from random import Random

from field import Field
from coherence import read_table, sufficient_field
from check_list import controls, score
from grouped import scores, decode, field_bound
from check_quadratic import Q, response


def planted():
    f = Field(3)
    w,d = (1,0,1,1,0),(0,1,1,0,1)
    n = len(w)
    for select,target,expected in zip(controls(w,d),(F(1),F(7,9),F(1)),({w},{w},{w,d}),strict=True):
        table = read_table(f,n,select)
        grouped = [[(i,j,side,0,colour,bit) for i,j,side,colour,bit in block]
                   for block in table]
        sc = lambda candidate: score(f,table,candidate)
        answers,report = decode(f,n,grouped,target,lambda _:True,sc)
        assert answers==expected
        print(select.__name__,'recovered',sorted(''.join(map(str,a)) for a in answers),
              'base',report[0],'energy',report[1],'degree',report[4])
    delta = F(1,12)
    old = sufficient_field(5,6,delta)
    new = field_bound(5,2,delta)
    assert (old,new)==(6561,729)
    print('Two triples, n=5, delta=1/12: old field',old,'new field',new)


def saturation():
    f = Field(2)
    L = 3*f.q
    block = []
    for i,j in product(range(L),repeat=2):
        t,z = divmod(i,3)
        v,h = divmod(j,3)
        _,c = response(f.digits[f.add[t][v]],0)
        block.append((i,j,0,0,(c+z+h)%3,0))
    base,A,energy,B,p = scores(f,[block]*f.q)
    assert (base,energy,B,p)==(F(2,3),F(4,9),1,1)
    assert set(A.values())=={F(2,9)}
    print('One quadratic register saturates the grouped energy bound 4/9.')


def stress():
    f = Field(1)
    rng = Random(23)
    for _ in range(30):
        L = 3*f.q
        table = [[(i,j,rng.randrange(2),rng.randrange(2),rng.randrange(3),rng.randrange(2))
                  for i,j in product(range(L),repeat=2) if rng.randrange(4)] for x in f.ids]
        base,A,energy,B,p = scores(f,table)
        for word in product(range(2),repeat=3):
            hits = 0
            upper = base
            for x,block in enumerate(table):
                y = f.evaluate(word,x)
                upper += A[x,y]/f.q
                shift = {(s,g,i):rng.randrange(3) for s,g,i in product(range(2),range(2),range(L))}
                for i,j,side,g,c,bit in block:
                    local,remote = (j,i) if side else (i,j)
                    trit = (f.dot[remote//3][y]+remote%3)%3
                    colour = (shift[side,g,local]+(-1 if side else 1)*trit)%3
                    hits += ((colour==c)==bit)
            assert F(hits,f.q*L*L)<=upper
    print('240 signed score bounds with arbitrary erasures and local offsets verified.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    planted()
    saturation()
    stress()
