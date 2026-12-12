"""Deterministic matching sampler using an even trace power.

The general constant in the proof is large. If the bound on sample
length exceeds n, using every matching is exact and costs less than
the theoretical bound. All trace comparisons use integer arithmetic.
"""


def transpose(a):
    return [list(row) for row in zip(*a)]


def mul(a,b):
    bt=transpose(b)
    return [[sum(x*y for x,y in zip(row,col)) for col in bt] for row in a]


def power(a,k):
    n=len(a)
    out=[[int(i==j) for j in range(n)] for i in range(n)]
    while k:
        if k&1:
            out=mul(out,a)
        k>>=1
        if k:
            a=mul(a,a)
    return out


def derivative_block(m,p):
    """Top right block of the (2p-1)st power of the symmetric dilation."""
    return mul(m,power(mul(transpose(m),m),p-1))


def length(n,inverse_epsilon=16384):
    dimension=2*n*(n+1)
    p=(dimension-1).bit_length()
    return p,64*p*inverse_epsilon**2


def trace_sample(matchings,p,count):
    """Construct count samples. The exact matrices store n times each residual."""
    n=len(matchings)
    rot=[[(i,(i+j)%n) for i in range(n)] for j in range(n)]
    union=[[0]*n for _ in range(n)]
    for edges in matchings:
        for i,j in edges:
            union[i][j]+=1
    # Block r uses matching i+r. The last block uses the gate rotation i.
    blocks=[[[0]*n for _ in range(n)] for _ in range(n+1)]
    sequence=[]
    for step in range(count):
        directions=[derivative_block(b,p) for b in blocks]
        # Centering subtracts the mean of these scores and preserves the argmin.
        scores=[sum(directions[-1][a][b] for a,b in rot[i]) for i in range(n)]
        for r in range(n):
            entries=[sum(directions[r][a][b] for a,b in group) for group in matchings]
            for i in range(n):
                scores[i]+=entries[(i+r)%n]
        selected=min(range(n),key=lambda j:scores[j])
        assert n*scores[selected]<=sum(scores)
        sequence.append(selected)
        for r in range(n+1):
            b=blocks[r]
            for i in range(n):
                for j in range(n):
                    b[i][j]-=union[i][j] if r<n else 1
            group=matchings[(selected+r)%n] if r<n else rot[selected]
            for i,j in group:
                b[i][j]+=n
    return sequence,blocks


def shifts(matchings):
    """Enumerate assignments on distinct sampled gates. Repeats add no new choices."""
    n=len(matchings)
    p,count=length(n)
    if n<=count:
        yield list(range(n))
        return
    seq,_=trace_sample(matchings,p,count)
    for r in range(n):
        yield list(dict.fromkeys((i+r)%n for i in seq))
