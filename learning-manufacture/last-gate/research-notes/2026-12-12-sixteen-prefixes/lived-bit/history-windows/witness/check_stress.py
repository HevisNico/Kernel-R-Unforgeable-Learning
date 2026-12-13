"""Finite stress tests independent of planted histories."""
from fractions import Fraction
from itertools import product
from random import Random

from coherence import soft_scores
from field import Field
from interpolate import roots


def compose(f,poly,word):
    out = {}
    for (i,j),val in poly.items():
        term = {i:val}
        for _ in range(j):
            next_term = {}
            for e,v in term.items():
                for h,b in enumerate(word):
                    if b:
                        next_term[e+h] = f.add[next_term.get(e+h,0)][v]
            term = next_term
        for e,v in term.items():
            out[e] = f.add[out.get(e,0)][v]
    return not any(out.values())


def main():
    rng = Random(260613)
    f = Field(2)
    words = list(product(range(2),repeat=4))
    for _ in range(90):
        poly = {(rng.randrange(6),rng.randrange(7)):rng.randrange(1,f.q)
                for _ in range(rng.randrange(1,14))}
        found = set(roots(f,poly,4))
        assert found == {w for w in words if compose(f,poly,w)}
    print('90 binary root lists match direct formal substitution.')
    f = Field(1)
    n = 3
    L = 3*f.q
    for _ in range(40):
        table = [[(i,j,rng.randrange(2),rng.randrange(3),rng.randrange(2))
                  for i,j in product(range(L),repeat=2) if rng.randrange(6)]
                 for _ in f.ids]
        base,A,energy,used = soft_scores(f,table)
        for word in product(range(2),repeat=n):
            bound = base
            hits = 0
            for x,block in enumerate(table):
                y = f.evaluate(word,x)
                bound += A[x,y]/f.q
                # Independently chosen local offsets are allowed to depend on
                # the word, the public x, the local index and the address.
                target = {(side,a,i):rng.randrange(3)
                          for side,a,i in product(range(2),range(3),range(L))}
                for i,j,side,a,bit in block:
                    local,remote = (j,i) if side else (i,j)
                    trit = (f.dot[remote//3][y]+remote%3)%3
                    hits += ((trit == target[side,a,local]) == bit)
            assert Fraction(hits,f.q*L*L) <= bound
    print('320 score bounds hold with moving addresses, both signs, erasures and local offsets.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    main()
