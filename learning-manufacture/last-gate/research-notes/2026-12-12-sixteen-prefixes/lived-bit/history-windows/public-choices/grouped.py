"""Group three indicators before interpolation. Entries are (i,j,side,group,colour,bit)."""
from collections import defaultdict
from fractions import Fraction as F
from math import ceil, floor

from interpolate import interpolate, roots


def scores(f, table):
    """Use one score for three linked addresses, keeping missing choices at zero."""
    L = 3*f.q
    rows = len(table)
    assert rows == f.q
    total_base = 0
    kept = 0
    A = {}
    seen = set()
    for x,block in enumerate(table):
        groups = defaultdict(list)
        cells = set()
        for i,j,side,group,colour,bit in block:
            assert 0<=i<L and 0<=j<L and (i,j) not in cells
            cells.add((i,j))
            assert side in (0,1) and bit in (0,1) and colour in (0,1,2)
            total_base += 2-bit
            kept += 1
            local,remote = (j,i) if side else (i,j)
            eta = (-colour)%3 if side else colour
            groups[side,group,local].append((remote,eta,2*bit-1))
            seen.add((side,group))
        for y in f.ids:
            trit = [(f.dot[t][y]+z)%3 for t in f.ids for z in range(3)]
            total = 0
            for entries in groups.values():
                hist = [0,0,0]
                for remote,eta,sign in entries:
                    hist[(eta-trit[remote])%3] += sign
                total += 3*max(hist)-sum(hist)
            A[x,y] = F(total,3*L*L)
    energy = sum(a*a for a in A.values()) / f.q
    density = F(kept,f.q*L*L)
    assert energy <= F(4*len(seen),9)*density
    return F(total_base,3*f.q*L*L), A, energy, len(seen), density


def degree(k,cost):
    def count(d):
        h = d//k
        return (h+1)*(d+1)-k*h*(h+1)//2
    low,high = -1,cost
    while low+1<high:
        mid = (low+high)//2
        if count(mid)>cost:
            high = mid
        else:
            low = mid
    return high


def certificate(f,k,A,gap,energy):
    """Return a certified low-cost plan, or report failure without inferring UNSAT."""
    q = f.q
    assert gap > 0 and k>=1
    margin = q*gap**2 - k*energy
    scales = [3,6,9,12,18,24,36,72]
    if margin>0:
        scales.append(1+ceil((2*q*gap+k*q)/margin))
    plans = []
    for scale in scales:
        mult = {ij:floor(scale*a) for ij,a in A.items() if scale*a>=1}
        loss = sum(max(scale*A[x,y]-mult.get((x,y),0) for y in f.ids) for x in f.ids)
        cost = sum(a*(a+1)//2 for a in mult.values())
        D = degree(k,cost)
        passed = D < scale*q*gap-loss
        if margin>0 and scale == scales[-1]:
            assert passed
        if passed:
            plans.append((cost,D,scale,mult))
    if not plans:
        raise ValueError('No sufficient interpolation margin')
    return min(plans,key=lambda t:t[:3])


def decode(f, n, table, target, verify, actual_score):
    """Target and actual_score use the entire grid as denominator, including erasures."""
    base,A,energy,used,p = scores(f,table)
    k = max(n-1,1)
    if target<=base:
        raise ValueError('No positive gap above the table baseline')
    cost,D,scale,mult = certificate(f,k,A,target-base,energy)
    poly = interpolate(f,k,mult,D)
    candidates = roots(f,poly,n)
    answers = {w for w in candidates if verify(w) and actual_score(w)>=target}
    return answers, (base,energy,used,p,D,cost)


def field_bound(n, groups, delta):
    """All cells kept. groups counts eligible triples, including both sides."""
    k = max(n-1,1)
    limit = max(k,F(4*k*groups,9)/(delta**2))
    q = 3
    while q<=limit:
        q *= 3
    return q
