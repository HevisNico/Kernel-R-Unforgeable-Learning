"""Deterministic weighted responses for proper E3-CNF, Python 3.10+.

Every inequality used in making a choice is compared with integers.
The anchored compiler uses three or four private rows per clause.
"""
from collections import Counter
from itertools import combinations
from math import isqrt, prod
import anchored as tw
from parity_repair import recover


def ceiling_root(a):
    return isqrt(a-1)+1 if a else 0


def masks(formula):
    variables = sorted({abs(lit) for c in formula for lit in c})
    ids = {x: 1 << j for j, x in enumerate(variables)}
    if not formula or 0 in ids:
        raise ValueError("use nonempty proper E3-CNF")
    encoded = []
    for c in formula:
        if len(c) != 3 or len(set(map(abs,c))) != 3:
            raise ValueError("three distinct variables are required")
        encoded.append([(sum(ids[abs(lit)] for lit in T),
                         -prod(1 if lit>0 else -1 for lit in T))
                        for k in (1,2,3) for T in combinations(c,k)])
    return variables, encoded


def objective(encoded, weights):
    f = Counter()
    for block, w in zip(encoded, weights, strict=True):
        for S, a in block:
            f[S] += a*w
    return {S:t for S,t in f.items() if t}


def evaluate(f, x):
    return sum(-v if (S & x).bit_count()%2 else v for S,v in f.items())


def condition(f, e, one):
    out = Counter()
    for S,t in f.items():
        out[S & ~e] += -t if one and S & e else t
    return {S:t for S,t in out.items() if t}


def score(f, beta):
    """E[f * (beta+f)^2], E[(beta+f)^2] under the uniform cube."""
    mu = f.get(0,0)
    second = sum(v*v for v in f.values())
    third = sum(a*b*f.get(S ^ T,0) for S,a in f.items() for T,b in f.items())
    return (beta*beta*mu + 2*beta*second + third,
            beta*beta + 2*beta*mu + second)


def tilted(f, n):
    """Derandomize the square density by exact conditional ratios."""
    if not f:
        return 0
    assert 0 not in f
    variance = sum(a*a for a in f.values())
    beta = ceiling_root(64*variance)
    num, den = score(f, beta)
    assert num > 0 and 81*num*num >= variance*den*den
    word = 0
    for j in range(n):
        e = 1 << j
        left = condition(f,e,False)
        a,b = score(left,beta)
        if b and a*den >= num*b:
            f,num,den = left,a,b
        else:
            f = condition(f,e,True)
            a,b = score(f,beta)
            assert b and a*den >= num*b
            word |= e
            num,den = a,b
    return word


def parallel(f, n):
    """Greedy disjoint parity conditions, then exact conditional expectation."""
    free = (1 << n)-1
    parts = []
    for S,a in sorted(f.items(),key=lambda z:(-abs(z[1]),z[0])):
        if S.bit_count() >= 2 and (S & free) == S:
            free ^= S
            parts.append((S, int(a<0)))
    # Uniform on the affine space. Free coordinates are either singletons
    # or the non-pivot coordinates of each chosen block.
    offset = 0
    directions = []
    for S,sign in parts:
        pivot = S & -S
        if sign:
            offset |= pivot
        rest = S ^ pivot
        while rest:
            e = rest & -rest
            directions.append(e | pivot)
            rest ^= e
    directions.extend(1<<j for j in range(n) if free & (1<<j))
    # A character first becomes nonrandom at its last affecting direction.
    buckets = [[] for _ in directions]
    for S,a in f.items():
        for j in reversed(range(len(directions))):
            if (directions[j]&S).bit_count()%2:
                buckets[j].append((S,a))
                break
    for direction,bucket in zip(directions,buckets):
        delta = sum(-a if (S&offset).bit_count()%2 else a for S,a in bucket)
        if delta < 0:
            offset ^= direction
    assert evaluate(f,offset) >= sum(abs(f[S]) for S,_ in parts)
    return offset


def linear(f, n):
    """Derandomize independent means sign(f_i)/16, with ties positive."""
    word = 0
    fixed = 0
    neg = sum(1<<j for j in range(n) if f.get(1<<j,0)<0)
    for j in range(n):
        e = 1<<j
        fixed |= e
        delta = 0
        for S,a in f.items():
            if S&e:
                rest = S & ~fixed
                flips = (S & word).bit_count() + (rest & neg).bit_count()
                delta += (-a if flips%2 else a)*16**(2-rest.bit_count())
        if delta < 0:
            word |= e
    return word


def response(encoded, weights, n, use_parallel=True):
    f = objective(encoded, weights)
    candidates = [tilted(f, n)]
    if use_parallel:
        candidates.extend((parallel(f,n),linear(f,n)))
    return max(candidates, key=lambda x:evaluate(f,x))


def construct(formula, count, use_parallel=True, try_repair=True):
    """Return count ordinary assignments. Total even for unsatisfiable inputs."""
    if count < 1:
        raise ValueError("count must be positive")
    variables,encoded = masks(formula)
    if try_repair:
        witness = recover(formula)
        if witness is not None:
            return [witness.copy() for _ in range(count)]
    n = len(variables)
    m = len(formula)
    a = max(1,(2*m-1).bit_length())
    h = ceiling_root((count+a-1)//a)
    miss = [0]*m
    out = []
    for _ in range(count):
        lo,hi = min(miss),max(miss)
        weights = [(h+1)**(t-lo)*h**(hi-t) for t in miss]
        bits = response(encoded, weights, n, use_parallel)
        word = {v:(bits>>j)&1 for j,v in enumerate(variables)}
        out.append(word)
        wrong = [j for j,c in enumerate(formula) if not tw.true(c,word)]
        if not wrong:
            # Repetition of a verified witness only improves the guarantee.
            return [word.copy() for _ in range(count)]
        for j in wrong:
            miss[j] += 1
    return out


def anchor_list(inst, use_parallel=True):
    """Apply the weighted method to the anchored encoding."""
    k=inst["k"]
    r=k//25
    base=construct(inst["f"],k-r,use_parallel)
    if all(tw.true(c,base[0]) for c in inst["f"]):
        return [base[0].copy() for _ in range(k)]
    return base + [inst["alpha"]]*r


def anchor_width(inst, words):
    return max((sum(not tw.true(c,x) for x in words)+d-1)//d
               for c,_,_,_,d in inst["blocks"])


def improved_table(inst, use_parallel=True):
    """When the affine sample construction is available, also compare with that list."""
    words=anchor_list(inst,use_parallel)
    width=anchor_width(inst,words)
    if (inst["k"]-1) % (25*len(inst["space"]))==0 and width>inst["k"]//25+1:
        return tw.at_threshold(inst)
    return tw.realize(inst,words)
