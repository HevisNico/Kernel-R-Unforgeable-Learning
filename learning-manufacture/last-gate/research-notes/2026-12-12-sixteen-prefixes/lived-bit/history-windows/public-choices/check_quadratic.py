"""A separate interface with public x and extra left colour wires."""
from fractions import Fraction
from itertools import product


def dot(a,b):
    return sum(u*v for u,v in zip(a,b,strict=True))%3


def Q(y):
    assert len(y)>=2 and len(y)%2==0
    return (y[0]**2+y[1]**2+sum(a*b for a,b in zip(y[2::2],y[3::2])))%3


def shift(d):
    # Q(y+g) - Q(y) - Q(g) = dot(d,y).
    return (2*d[0]%3,2*d[1]%3) + tuple(d[i^1] for i in range(2,len(d)))


def response(d,b):
    """Chosen register and colour predicted false. Omit a known additive phase."""
    return tuple((-x)%3 for x in d[:b]), -Q(shift(d[b:]))%3


def check(m,b):
    words = list(product(range(3),repeat=m))
    rows = [(d,*response(d,b)) for d in words]
    assert len({j for _,j,c in rows})==3**b
    expected = Fraction(2,3)+Fraction(2,3*3**((m-b)//2))
    clean = set()
    for y in words:
        hits = 0
        for d,j,c in rows:
            actual = (dot(d,y)+dot(j,y[:b])+Q(y[b:]))%3
            assert (actual-c)%3 == Q(tuple((a+t)%3 for a,t in zip(y[b:],shift(d[b:]))))
            hits += actual != c
        assert Fraction(hits,len(words))==expected
        if b==0:
            clean.add(Fraction(hits-int(Q(y)!=0),len(words)-1))
    print(f'q={3**m}, B={3**b}: exact score {expected} for each of {len(words)} symbols.')
    if clean:
        assert min(clean)==(expected*len(words)-1)/(len(words)-1)
        print('  Minimum with both origin cancellations removed:',min(clean))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    for args in [(2,0),(3,1),(4,0),(4,2)]:
        check(*args)
