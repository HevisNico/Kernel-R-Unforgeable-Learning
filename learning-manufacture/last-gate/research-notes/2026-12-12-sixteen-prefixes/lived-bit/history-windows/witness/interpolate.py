"""Hasse interpolation and binary roots by successive coefficient substitution."""
from math import comb


def equations(f, monomials, mult):
    for (x,y), r in mult.items():
        for u in range(r):
            for v in range(r-u):
                row = []
                for i,j in monomials:
                    if i < u or j < v:
                        row.append(0)
                        continue
                    b = (comb(i,u)*comb(j,v)) % 3
                    a = f.mul[f.power(x,i-u)][f.power(y,j-v)]
                    row.append(f.mul[b][a])
                yield row


def nonzero_kernel(f, rows, width):
    """Incremental elimination for a homogeneous system with more columns than rows."""
    pivots = {}
    for row in rows:
        for i in range(width):
            if not row[i]:
                continue
            if i not in pivots:
                inv = f.inv[row[i]]
                pivots[i] = [f.mul[inv][a] for a in row]
                break
            scale = f.neg[row[i]]
            row = [f.add[a][f.mul[scale][b]] for a,b in zip(row,pivots[i])]
    out = [0]*width
    out[next(j for j in range(width) if j not in pivots)] = 1
    for i in sorted(pivots,reverse=True):
        t = 0
        for j in range(i+1,width):
            t = f.add[t][f.mul[pivots[i][j]][out[j]]]
        out[i] = f.neg[t]
    assert any(out)
    return out


def interpolate(f, k, mult, D):
    monomials = [(i,j) for j in range(D//k+1) for i in range(D-k*j+1)]
    assert len(monomials) > sum(m*(m+1)//2 for m in mult.values())
    v = nonzero_kernel(f,equations(f,monomials,mult),len(monomials))
    for row in equations(f,monomials,mult):
        value = 0
        for a,b in zip(row,v):
            value = f.add[value][f.mul[a][b]]
        assert value == 0
    return {ij:a for ij,a in zip(monomials,v) if a}


def normalize(poly):
    shift = min(i for i,j in poly)
    return {(i-shift,j):a for (i,j),a in poly.items()}


def substitute(f, poly, bit):
    """Q(X, bit + X*Y), divided by the largest common power of X."""
    out = {}
    for (i,j),a in poly.items():
        terms = range(j+1) if bit else (j,)
        for h in terms:
            index = (i+h,h)
            b = f.mul[a][comb(j,h) % 3]
            out[index] = f.add[out.get(index,0)][b]
    return normalize({ij:a for ij,a in out.items() if a})


def roots(f, poly, n):
    """Return all binary P of length n for which Q(X,P(X)) vanishes identically."""
    frontier = [((), normalize(poly))]
    cap = max(j for i,j in poly)
    for _ in range(n):
        later = []
        for prefix,p in frontier:
            for bit in (0,1):
                at_zero = 0
                for (i,j),a in p.items():
                    if i == 0 and (j == 0 or bit):
                        at_zero = f.add[at_zero][a]
                if not at_zero:
                    later.append((prefix+(bit,),substitute(f,p,bit)))
        assert len(later) <= cap
        frontier = later
    return [word for word,p in frontier if all(j > 0 for i,j in p)]
