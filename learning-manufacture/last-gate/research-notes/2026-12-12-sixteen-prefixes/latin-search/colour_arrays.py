"""Graphs encoded by full gated arrays obtained by swaps in a binary XOR table.

Graph vertices are numbered 0,...,r-1. Colours are numbered 0,...,3.
"""
from latin_search import separation, verifies


def power2(m):
    return 1 << (m-1).bit_length()


def build(r, edges, t=None):
    """Return A and decoding metadata. Takes quadratic space in the order n."""
    edges = [tuple(sorted(e)) for e in edges]
    if (r < 1 or len(set(edges)) != len(edges) or
            not all(0 <= u < v < r for u,v in edges)):
        raise ValueError("use a nonempty vertex set and a simple graph")
    p = 2+len(edges)
    if t is None:
        t = power2(p)
    if not isinstance(t,int) or t < p or t & (t-1):
        raise ValueError("padding must be a power of two at least 2+|E|")
    B = power2(2*r+4)
    L = 4*t
    n = 2*B*L

    def index(v,g=0,h=0):
        return (2*v+g)*L+h

    # Start with all XOR matchings, initially inactive at 0.
    A = [[(j^i,0,0) for j in range(n)] for i in range(n)]
    seen = set()

    def trade(i,u,v,bit):
        a,b = index(u),index(v)
        c = a^b
        y,y2 = a,b^i
        assert c >= 2*L
        for s in ((i,y),(i,y2),(c,y),(c,y2)):
            assert s not in seen
            seen.add(s)
        assert A[i][y][0] == A[c][y2][0] == a^i
        assert A[i][y2][0] == A[c][y][0] == b
        A[i][y] = (b,bit,1)
        A[i][y2] = (a^i,bit,1)
        A[c][y] = (a^i,0,0)
        A[c][y2] = (b,0,0)

    # Guard x0 = 1. Both crosses have label 0 in a guard.
    for bit in (0,1):
        u,v = 2*r+2*bit,2*r+2*bit+1
        A[0][index(u)] = (index(u),1,1)
        A[0][index(v)] = (index(v),1,0)
        for a,b in ((u,v),(v,u)):
            trade(1,a,b,bit)
            for y in (index(a),index(b)^1):
                A[1][y] = (A[1][y][0],bit,0)

    # Two sign choices correspond to which of the two colour bits must differ.
    for i,(u,v) in enumerate(edges,2):
        for bit in (0,1):
            trade(i,2*u+bit,2*v+bit,bit)

    # Distinct internal matchings. The shift in h does not affect the sign.
    for a in (0,1):
        for b in (0,1):
            for h in range(t):
                i = index(0,a^b,p+a*t+h)
                for j in range(n):
                    A[i][j] = (j^i, int((j//L)%2 == a), 0)

    info = dict(n=n,B=B,L=L,t=t,r=r,edges=edges)
    return A,info


def decode(info,word):
    y = word[1]
    return [y[4*v*info["L"]] + 2*y[(4*v+2)*info["L"]]
            for v in range(info["r"])]


def extend(info,colours):
    if len(colours) != info["r"] or any(c not in range(4) for c in colours):
        raise ValueError("supply one two-bit colour per vertex")
    n,L = info["n"],info["L"]
    x = [0]*n
    x[0] = 1
    for i,(u,v) in enumerate(info["edges"],2):
        val = colours[u]^colours[v]
        if val == 0:
            return None
        x[i] = val & 1  # bit 0 is active at x_i=1
    side = [0]*n
    for j in range(n):
        block = j//(2*L)
        if block//2 < len(colours):
            side[j] = (colours[block//2] >> (block%2)) & 1
    return x,side,side.copy()


def structure(A,info):
    """Audit the projection without relying on equality of entire blocks."""
    n,B,t,L,r,E = (info[key] for key in ("n","B","t","L","r","edges"))
    assert n == 8*B*t == len(A)
    assert separation(A) == 2*t
    assert sum(k != i^j for i,row in enumerate(A)
               for j,(k,p,q) in enumerate(row)) == 4*(2*len(E)+4)
    for a in range(2*r):
        j=2*L*a
        assert A[0][j] == (j,0,0)
    for b in (0,1):
        u,v = (2*r+2*b)*2*L,(2*r+2*b+1)*2*L
        assert (A[0][u],A[0][v]) == ((u,1,1),(v,1,0))
        assert (A[1][u],A[1][v]) == ((v,b,0),(u,b,0))
    for i,(u,v) in enumerate(E,2):
        for bit in (0,1):
            assert A[i][(2*u+bit)*2*L] == ((2*v+bit)*2*L,bit,1)
