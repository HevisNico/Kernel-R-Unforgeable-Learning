"""Public table to binary witness list. No random coins or candidate correctness oracle."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import floor

from interpolate import interpolate, roots


def read_table(f, n, selector):
    """Call selector(r,s) only with the two public vectors.

    It returns None or (side, raw index on that side, truth bit). Repeated
    indices have their full weight even if two expanded challenges coincide.
    """
    full = []
    idx = list(product(f.ids,range(3)))
    for x in f.ids:
        same = [f.vector(n,x,t,z) for t,z in idx]
        block = []
        for i,r in enumerate(same):
            for j,s in enumerate(same):
                answer = selector(r,s)
                if answer is not None:
                    side,addr,bit = answer
                    assert side in (0,1) and bit in (0,1)
                    block.append((i,j,side,addr,bit))
        full.append(block)
    return full


def soft_scores(f, table):
    """Compute rational upper scores for every public x and hypothetical y=P(x)."""
    L = 3*f.q
    total_base = 0
    A = {}
    seen = set()
    for x,block in enumerate(table):
        groups = defaultdict(list)
        for i,j,side,addr,bit in block:
            total_base += 2-bit
            local,remote = (j,i) if side else (i,j)
            groups[side,addr,local].append((remote,2*bit-1))
            seen.add((side,addr))
        for y in f.ids:
            trit = [(f.dot[t][y]+z) % 3 for t in f.ids for z in range(3)]
            total = 0
            for entries in groups.values():
                hist = [0,0,0]
                for remote,sign in entries:
                    hist[trit[remote]] += sign
                total += 3*max(hist)-sum(hist)
            A[x,y] = Fraction(total,3*L*L)
    energy = sum(a*a for a in A.values()) / f.q
    assert energy <= Fraction(2*len(seen),9)
    return Fraction(total_base,3*f.q*L*L), A, energy, len(seen)


def plan(f, n, A, gap, scales=()):
    """Find a certified interpolation degree. Small tables can beat the worst-case bound."""
    k = max(n-1,1)
    if gap <= 0 or f.q <= k:
        raise ValueError('Need a positive score gap and q greater than the degree bound.')
    plans = []
    for scale in tuple(scales)+(2/gap,):
        if scale <= 0:
            continue
        mult = {ij:floor(scale*a) for ij,a in A.items() if scale*a >= 1}
        loss = sum(max(scale*A[x,y]-mult.get((x,y),0) for y in f.ids) for x in f.ids)
        cost = sum(m*(m+1)//2 for m in mult.values())
        D = 0
        while (D//k+1)*(D+1)-k*(D//k)*(D//k+1)//2 <= cost:
            D += 1
        if D < scale*f.q*gap-loss:
            plans.append((cost,D,scale,loss,mult))
    if not plans:
        raise ValueError("Insufficient interpolation margin. Increase q or use a stronger target.")
    return min(plans,key=lambda t:t[:2])


def decode(f, n, table, threshold, verify, actual_score, scales=(3,6,9)):
    """verify and actual_score only filter the lists after interpolation.

    For a general board these evaluate F(w) and replay the compiled wires
    for a supplied w. They do not answer any questions about a hidden w.
    """
    base,A,energy,used = soft_scores(f,table)
    gap = threshold-base
    cost,D,scale,loss,mult = plan(f,n,A,gap,scales)
    k = max(n-1,1)
    poly = interpolate(f,k,mult,D)
    candidates = roots(f,poly,n)
    out = {w for w in candidates if verify(w) and actual_score(w) >= threshold}
    report = dict(used=used, base=base, energy=energy, cost=cost, D=D, scale=scale,
                  loss=loss, binary_roots=len(candidates))
    return out,report


def sufficient_field(n, addresses, delta):
    """Worst-case bound before observing any answers, for rational delta."""
    k = max(n-1,1)
    q = 3
    while q <= max(k, Fraction(16*k*addresses,9)/(delta**2)):
        q *= 3
    return q
