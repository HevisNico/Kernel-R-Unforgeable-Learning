"""Public choices in the unmodified repeated verifier of PR 66. No word as input."""
from fractions import Fraction
from itertools import product


def find_cut(r, s):
    """Return side, block number, and the remaining coefficients before that copy."""
    plus = tuple((b+a)%3 for a,b in zip(r,s,strict=True))
    diff = tuple((b-a)%3 for a,b in zip(r,s,strict=True))
    for j in range(len(r)):
        for side, coeffs in enumerate((diff[:j]+plus[j:],
                                      tuple(-v % 3 for v in plus[:j])+diff[j:])):
            if sum(v != 0 for v in coeffs) <= 2:
                return side,j,coeffs
    return None


def predict(r, s):
    """Return side, copy, wire type, witness index, and excluded colour.

    Coherent scoring uses w in each copy. Two final public trits are included.
    """
    choice = find_cut(r[:-1],s[:-1])
    if choice is None:
        return 0,0,'origin',0,0
    side,j,coeffs = choice
    phase = (s[-1]+(-1 if side else 1)*r[-1])%3
    live = [(i,a) for i,a in enumerate(coeffs) if a]
    kind,index = 'origin',0
    if len(live)==2:
        index,val = live.pop()
        if val==2:
            kind = 'bit'     # +w_i
        else:
            kind = 'slack'   # +2-w_i
            phase = (phase+2)%3
    delta = live[0][1] if live else 0
    excluded = next(c for c in range(3) if c not in (phase,(phase+delta)%3))
    return side,j,kind,index,excluded


def profile(f, n):
    counts = [0,0,0]
    for x in f.ids:
        vectors = [f.vector(n,x,t,0)[:-1] for t in f.ids]
        for r,s in product(vectors,repeat=2):
            counts[0] += all((a+b)%3==0 for a,b in zip(r,s))
            counts[1] += r==s or all((a+b)%3==0 for a,b in zip(r,s))
            counts[2] += find_cut(r,s) is not None
    return tuple(Fraction(2,3)+Fraction(c,3*f.q**3) for c in counts)


def by_degree(m):
    """Long-word formula. Count elements in each proper subfield only once."""
    q = 3**m
    elements = {}
    total = Fraction(1)    # x=0 has weight at most one.
    for d in range(1,m+1):
        if m%d:
            continue
        elements[d] = 3**d - sum(c for a,c in elements.items() if d%a==0)
        p = Fraction(1,3**d)
        total += (elements[d]-int(d==1))*(2*p-p*p)
    assert sum(elements.values())==q
    return Fraction(2,3)+total/(3*q)


if __name__ == '__main__':
    from field import Field
    for m in (1,2,3):
        f=Field(m)
        for n in sorted({5,6*m-1}):
            ans=profile(f,n)
            print(f'q={f.q}, n={n}:', *(str(s) for s in ans), float(ans[-1]))
            if n>=6*m-1:
                assert ans[-1]==by_degree(m)
