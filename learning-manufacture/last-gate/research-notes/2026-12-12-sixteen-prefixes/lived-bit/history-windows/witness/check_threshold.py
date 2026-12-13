"""Public shortcut, strict decoding certificate and corrupted outer symbols."""
from itertools import product
from fractions import Fraction

from field import Field
from interpolate import interpolate, roots
from coherence import decode, plan, read_table, sufficient_field
from check_list import trit, score


def main():
    f = Field(3)
    n = 5
    k = n-1
    w = (1,0,1,1,0)
    # This selector never sees a witness. Take advantage of cancellation.
    def cancel(r,s):
        forced = all((a+b)%3 == 0 for a,b in zip(r,s))
        return 0,0,int(forced)

    public = read_table(f,n,cancel)
    scores = {score(f,public,v) for v in product(range(2),repeat=n)}
    easy = Fraction(2,3) + Fraction(1,3*f.q)
    assert min(scores) >= easy
    print('Blind cancellation on expanded vectors:', min(scores), 'for all 32 words',
          '(guaranteed at least',str(easy)+')')

    # With labelled grid indices, the decoder can tell t1 + t2 = 0 directly.
    # This rule avoids exploiting any additional collisions in the expansion.
    indexed = []
    for x in f.ids:
        block = []
        for i,j in product(range(3*f.q),repeat=2):
            flag = (f.add[i//3][j//3]==0 and (i+j)%3==0)
            block.append((i,j,0,0,int(flag)))
        indexed.append(block)
    assert {score(f,indexed,v) for v in product(range(2),repeat=n)} == {easy}
    print('Blind indexed score:',easy,'for every word')

    # The worst-case field bound is met with one allowed address, n=2 and delta=1/3.
    assert sufficient_field(2,1,Fraction(1,3)) == f.q
    target = (0,1)
    def fixed(r,s):
        return 0,0,int((trit(r,target)+trit(s,target))%3 == 0)
    single = read_table(f,2,fixed)
    out,report = decode(f,2,single,Fraction(1),lambda _:True,
                        lambda v:score(f,single,v),scales=())
    assert out == {target} and report['used']==1
    print('Worst-case scale on one allowed address: recovered 01, degree',report['D'])

    # Exercise genuine higher Hasse multiplicities, with twelve wrong symbols.
    bad = set(range(12))
    points = {x:f.add[f.evaluate(w,x)][int(x in bad)] for x in f.ids}
    A = {(x,y):Fraction(int(points[x]==y),3) for x in f.ids for y in f.ids}
    cost,D,scale,loss,mult = plan(f,n,A,Fraction(5,27),scales=(6,))
    assert scale == 6 and cost == 81 and loss == 0 and set(mult.values()) == {2}
    poly = interpolate(f,k,mult,D)
    candidates = roots(f,poly,n)
    good = lambda v: sum(f.evaluate(v,x)==points[x] for x in f.ids) >= 15
    assert {v for v in candidates if good(v)} == {w}
    assert [v for v in product(range(2),repeat=n) if good(v)] == [w]
    print('12 wrong outer symbols of 27, multiplicity 2, cost',cost,'degree',D,'recovered 10110')

    # Test the degenerate grid. Failure to certify must never mean UNSAT.
    try:
        plan(f,n,{(x,y):Fraction(1,3) for x in f.ids for y in f.ids},Fraction(1,3))
    except ValueError as ex:
        assert 'Insufficient' in str(ex)
    else:
        raise AssertionError('unsafe plan accepted')
    print('Missing interpolation margin correctly reported as inconclusive.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    main()
