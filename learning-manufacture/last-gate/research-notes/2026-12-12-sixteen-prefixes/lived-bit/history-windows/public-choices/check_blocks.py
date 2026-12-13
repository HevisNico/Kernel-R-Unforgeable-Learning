"""Exact positive moment matching on nonzero power sequences."""
from fractions import Fraction as F
from itertools import product
from field import Field


def solve(matrix):
    rows = [row[:] + [F(i==0)] for i,row in enumerate(matrix)]
    for j in range(len(rows)):
        pivot = rows[j][j]
        assert pivot
        rows[j] = [v/pivot for v in rows[j]]
        for i,row in enumerate(rows):
            if i==j:
                continue
            a = row[j]
            rows[i] = [u-a*v for u,v in zip(row,rows[j],strict=True)]
    return [row[-1] for row in rows]


def intact_blocks(f, L, frequencies):
    """Cover both sides, every boundary and any extra bit touching one block."""
    n = 3*L
    good = set(frequencies[1:])
    count = 0
    for x in range(1,f.q):
        vectors = [f.vector(n,x,t,0)[:-1] for t in f.ids]
        for r,s in product(vectors,repeat=2):
            A = tuple((b+a)%3 for a,b in zip(r,s,strict=True))
            D = tuple((b-a)%3 for a,b in zip(r,s,strict=True))
            if not any(A) or not any(D):
                continue
            count += 1
            minus_A = tuple((-a)%3 for a in A)
            for j in range(n+1):
                for v in (D[:j]+A[j:], minus_A[:j]+D[j:]):
                    # Any additional bit can spoil at most one good block.
                    assert sum(v[start:start+L] in good for start in range(0,n,L)) >= 2
    from public_grid import by_degree
    assert count>0 and 1-F(count,3*f.q**3)==by_degree(f.m)
    print(count, 'unmarked vector choices checked at all boundaries on both sides.')


def check(m):
    f = Field(m)
    L = 2*m*(4*f.q**2-1).bit_length()
    D = sorted({f.vector(L,x,t,0)[:-1] for x in range(1,f.q) for t in f.ids})
    assert D[0]==(0,)*L
    intact_blocks(f, L, D)
    G = [[F(-1,2)**sum(a!=b for a,b in zip(u,v,strict=True)) for v in D] for u in D]
    for i,row in enumerate(G):
        assert row[i]==1 and sum(map(abs,row))-1 <= F(1,4)
        assert all(abs(z)<=F(1,4*f.q**2) for j,z in enumerate(row) if i!=j)
    c = solve(G)
    assert abs(c[0]-1)+sum(map(abs,c[1:]))<=F(1,3)
    for i,d in enumerate(D):
        assert c[D.index(tuple(-a%3 for a in d))]==c[i]
        assert sum(a*b for a,b in zip(c,G[i],strict=True))==int(i==0)
    print(f'q={f.q}: length {L}, {len(D)} distinct frequencies. Gram system verified exactly.')
    if m == 1:
        # Evaluate the real density using cos(2*pi*a/3) in {1,-1/2}.
        marginals = [[F(0)]*3 for _ in D]
        for word in product((0,1),repeat=L):
            dot = [sum(a*b for a,b in zip(word,d,strict=True)) for d in D]
            rho = sum(a*(1 if (2*u-sum(d))%3==0 else F(-1,2))
                      for d,a,u in zip(D,c,dot,strict=True))
            assert rho >= F(2,3)
            for i,v in enumerate(dot):
                marginals[i][v%3] += rho/(2**L)
        assert marginals[0]==[1,0,0]
        assert all(h==[F(1,3)]*3 for h in marginals[1:])
        print('All 4096 binary words checked. Positive mass and exact uniform nonzero projections.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    for dimension in (1,2):
        check(dimension)
