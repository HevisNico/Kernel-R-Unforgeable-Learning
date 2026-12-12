"""List constructions for Kernel R. Python 3.10+ and the standard library.
A formula is a nonempty sequence of triples of signed, nonzero integers.
The structured input includes the formula and the odd length k.
"""
from collections import Counter
from itertools import combinations, product
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from transfer_families import build, defects, probe


def variables(F):
    return sorted({abs(lit) for c in F for lit in c})


def literal(x, lit):
    bit = x[abs(lit)]
    return int(bit == '*' or bit == int(lit > 0))


def fails(c, x):
    return not any(literal(x, lit) for lit in c)


def private(a, slot=0):
    """Output (t1,t2,t3,h,u1,u2,u3) with one chosen error if a=000."""
    t = [0, 0, 0]
    if any(a):
        t[a.index(1)] = 1
        return (*t, t[0]+t[1], *(b-e for b,e in zip(a,t)))
    if slot >= 2:
        t[slot-2] = 1
    return (*t, int(slot == 0) + t[0]+t[1], 0, 0, 0)


def guard_values(parts):
    _, d, w = parts
    x = dict.fromkeys(range(1, max(w)+1), 0)
    x[1] = 1
    for bit in d:
        x[bit] = 1
    return x


def original_probes(parts):
    _, d, _ = parts
    for mark in (1, 0):
        for i, bit in enumerate(d):
            z = probe(parts, i)
            z[bit] = mark
            yield z


def original_targets(F, k, Z):
    """Compile a wildcard list to row-indexed words in the branch transfer format."""
    rows, pos, s, parts = build(F, k)
    count = Counter()
    for x in Z:
        y = guard_values(parts)
        for lit, idx in pos.items():
            y[idx] = literal(x, lit)
        for j, c in enumerate(F):
            r = rows[s-5*len(F)+5*j:s-5*len(F)+5*j+5]
            a = tuple(y[pos[lit]] for lit in c)
            ids = [r[0][0],r[0][1],r[1][1],-r[0][2],*(row[2] for row in r[2:])]
            y.update(zip(ids, private(a, count[j] % 5)))
            count[j] += int(not any(a))
        yield y


def signed_system(F, k):
    """Signed version using the simple odd guard. ID 1 is the mark."""
    assert k >= 3 and k % 2 == 1
    vs = variables(F)
    idx = {x:i+2 for i,x in enumerate(vs)}
    rows = []
    top = 1+len(vs)
    for c in F:
        t, b, e, h = range(top+1, top+5)
        rows.extend([(t,b,-h), (h,e,-1)])
        for j, lit in enumerate(c):
            complement = -idx[abs(lit)] if lit > 0 else idx[-lit]
            rows.append(((t,b,e)[j], complement, top+5+j))
        top += 7
    v = list(range(top+1, top+k+1))
    rows.extend((1, v[i], v[(i+1)%k]) for i in range(k))
    return rows, idx, v


def signed_probe(F, idx, v, i):
    z = dict.fromkeys(range(1,max(v)+1), 0)
    for j,c in enumerate(F):
        for b,lit in enumerate(c):
            z[1+len(idx)+7*j+5+b] = int(lit < 0)
    for j in range(len(v)):
        z[v[(i+1+j)%len(v)]] = j%2
    return z


def signed_targets(F, idx, v, Z):
    counts = Counter()
    for x in Z:
        y = dict.fromkeys(range(1,max(v)+1), 0)
        y[1] = 1
        for bit, j in idx.items():
            y[j] = x[bit]
        for j, c in enumerate(F):
            a = tuple(literal(x, lit) for lit in c)
            start = 2+len(idx)+7*j
            y.update(zip(range(start,start+7),private(a, counts[j]%5)))
            counts[j] += int(not any(a))
        yield y


def compile_transfer(rows, s, targets):
    """The guard occupies rows s through the end. Use transfers on copies."""
    ys = list(targets)
    assert len(ys) == len(rows)-s and all(y[1] == 1 for y in ys)
    supports = [set() for _ in rows]
    for i, y in enumerate(ys):
        for j in defects(rows, y):
            supports[j].add(s+i)
    def T(x):
        if x[1]:
            return x.copy()
        return ys[min(defects(rows[s:],x))].copy()
    return T, supports


def greedy_colors(F):
    graph = {x:set() for x in variables(F)}
    for c in F:
        assert len(c) == len(set(map(abs,c))) == 3 and 0 not in c
        for a,b in combinations(map(abs,c),2):
            graph[a].add(b)
            graph[b].add(a)
    colors = {}
    for x in graph:
        used = {colors[v] for v in graph[x] if v in colors}
        colors[x] = next(j for j in range(len(used)+1) if j not in used)
    return colors


def period_size(colors):
    return 2 << max(colors.values()).bit_length()


def period(colors, S=(), sign=1):
    """Exact block. If S is nonempty, condition the parity on S to sign."""
    size = period_size(colors)
    for seed in range(size):
        x = {j:((size//2 | color) & seed).bit_count()%2
             for j,color in colors.items()}
        if not S:
            yield x
            continue
        for free in range(4):
            y = x.copy()
            for b,j in enumerate(S[:-1]):
                y[j] = (free >> b) & 1
            y[S[-1]] = (int(sign<0) + sum(y[j] for j in S[:-1])) % 2
            yield y


def coefficients(c):
    # chi_j(x)=(-1)^x_j. 8*sat(c,x)=7 + a_c dot chi(x).
    polarity = {abs(lit):1 if lit>0 else -1 for lit in c}
    return {S:-prod(polarity[j] for j in S)
            for size in (1,2,3) for S in combinations(sorted(polarity),size)}


def margin(F):
    A = [coefficients(c) for c in F]
    d = len(set().union(*A))
    v = Counter()
    for step in range(7*d+1):
        a = next((a for a in A if sum(v[S]*e for S,e in a.items()) <= 0),None)
        if a is None:
            v = {S:t for S,t in v.items() if t}
            assert 0 < sum(map(abs,v.values())) <= 7*d
            return v
        if step == 7*d:
            return None
        v.update(a)


def cycle(block, count):
    return [block[i%len(block)] for i in range(count)]


def biased_list(colors, k, v):
    V = sum(map(abs,v.values()))
    q, rem = divmod(k,4*period_size(colors))
    num = {S:q*abs(t)//V for S,t in v.items()}
    ranked = sorted(v,key=lambda S:q*abs(v[S])%V,reverse=True)
    for S in ranked[:q-sum(num.values())]:
        num[S] += 1
    result = []
    for S,n in num.items():
        if n:
            result.extend(list(period(colors,S,1 if v[S]>0 else -1))*n)
    result.extend(cycle(list(period(colors)),rem))
    assert len(result) == k
    return result


def error(F,Z):
    return max(sum(fails(c,x) for x in Z) for c in F)


def width(F,Z):
    return (error(F,Z)+4)//5


def small_solution(F):
    """Bounded search used only on fewer than 16 clauses."""
    def extend(i, x):
        if i == len(F):
            return {j:x.get(j,0) for j in variables(F)}
        for lit in F[i]:
            bit = int(lit>0)
            if x.get(abs(lit),bit) == bit:
                z = extend(i+1, {**x,abs(lit):bit})
                if z is not None:
                    return z
        return None
    return extend(0,{})


def construct(F,k):
    """Signed family. Deterministic total algorithm with a promise guarantee."""
    colors = greedy_colors(F)
    if len(F)<16:
        x = small_solution(F)
        if x is not None:
            return [x]*k
    basic = cycle(list(period(colors)),k)
    v = margin(F)
    if v is None:
        return basic
    return min((basic, biased_list(colors,k,v)),key=lambda Z:width(F,Z))


def wildcard_list(F,k):
    """Deterministic conditional expectation. Exact rational arithmetic.
    Works on proper triples even without the satisfiability promise.
    """
    from fractions import Fraction as Q
    from math import isqrt
    assert all(len(set(map(abs,c)))==len(c)==3 for c in F)
    xs=variables(F)
    assert xs and xs[0]>0
    L=2*k
    N=L+len(xs)+5*len(F)
    lo,hi=Q(0),Q(1)
    while N*(hi-lo)>1:
        mid=(lo+hi)/2
        if 40*mid>=(1-mid)**3:
            hi=mid
        else:
            lo=mid
    q=hi
    v=(1-q)/2
    h=1+isqrt(L-1)
    b=Q(h+1,h)
    events=[(j,) for j in xs]+[tuple(c) for c in F]
    p=[q]*len(xs)+[v**3]*len(F)
    factor=[1+(b-1)*pj for pj in p]
    weight=[Q(1) for _ in events]
    adjacent={j:[] for j in xs}
    for i,e in enumerate(events):
        for lit in e:
            adjacent[abs(lit)].append(i)

    def probability(e,word):
        if len(e)==1:
            return Q(int(word[e[0]]=='*'))
        if any(abs(lit) in word and literal(word,lit) for lit in e):
            return Q(0)
        return v**sum(abs(lit) not in word for lit in e)

    result=[]
    for _ in range(L):
        word={}
        for j in xs:
            def score(value):
                word[j]=value
                return sum(weight[i]/factor[i]*probability(events[i],word)
                           for i in adjacent[j])
            word[j]=min((0,1,'*'),key=score)
        for i,e in enumerate(events):
            weight[i]=weight[i]*(1+(b-1)*probability(e,word))/factor[i]
        assert sum(weight)<=len(events)
        result.append(word)
    return result
