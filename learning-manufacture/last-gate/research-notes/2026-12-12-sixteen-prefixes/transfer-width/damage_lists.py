"""Deterministic weighted responses and damage lists. Python 3.10+.

Input clauses are disjunctions of exactly three signed distinct variables.
Integer masks use bit i-1 for variable i. All arithmetic in the construction
is exact. This reference implementation favors transparency over speed.
"""
from collections import defaultdict
from itertools import product
from math import isqrt


def validate(formula):
    if not formula or any(len(c) != 3 or 0 in c or len(set(map(abs,c))) != 3
                          for c in formula):
        raise ValueError("nonempty E3-CNF on distinct variables required")
    vs = sorted({abs(l) for c in formula for l in c})
    if vs != list(range(1, len(vs)+1)):
        raise ValueError("renumber formula variables consecutively from one")
    return len(vs)


def literal(l, word):
    return ((word >> (abs(l)-1)) & 1) ^ (l < 0)


def missed(formula, word):
    return [j for j,c in enumerate(formula) if not any(literal(l,word) for l in c)]


def anchor(formula):
    """Three-wise independent affine sample. No satisfying assignment is supplied."""
    n = validate(formula)
    half = 1 << (n-1).bit_length()
    best, cost = 0, len(formula)+1
    for a,b in product(range(half), (0,1)):
        x = sum((b ^ ((a & i).bit_count() & 1)) << i for i in range(n))
        count = len(missed(formula,x))
        if count < cost:
            best, cost = x, count
    assert 8*cost <= len(formula)
    return best


def score_poly(formula, weights):
    """Walsh coefficients of sum_j weight[j]*(1 - 8*damage[j])."""
    poly = defaultdict(int)
    for c,w in zip(formula,weights):
        coeff = {0:1}
        for l in c:
            bit = 1 << (abs(l)-1)
            coeff.update({a|bit: v if l > 0 else -v for a,v in coeff.items()})
        for a,v in coeff.items():
            if a:
                poly[a] -= w*v
    return {a:z for a,z in poly.items() if z}


def multiply(left, right):
    out = defaultdict(int)
    for a,c in left.items():
        for b,d in right.items():
            out[a ^ b] += c*d
    return {a:c for a,c in out.items() if c}


def maximize_conditional(poly, n):
    """At step i, evaluate terms whose last free sign is sign i."""
    layers = [[] for _ in range(n)]
    for a,c in poly.items():
        if a:
            layers[a.bit_length()-1].append((a,c))
    word = 0
    for i,layer in enumerate(layers):
        delta = sum(-c if (a & word).bit_count() & 1 else c for a,c in layer)
        if delta < 0:
            word |= 1 << i
    return word


def cubic_response(poly, n):
    """Use the first three moments of the score to choose a good assignment."""
    v = sum(c*c for c in poly.values())
    if not v:
        return 0
    u = isqrt(256*v - 1) + 1
    sq = multiply({**poly,0:2*u},{**poly,0:2*u})
    test = multiply({**{a:512*z for a,z in poly.items()},0:-u},sq)
    assert test[0] > 0
    word = maximize_conditional(test,n)
    g = sum(-c if (a & word).bit_count() & 1 else c for a,c in poly.items())
    assert 512*g > u
    return word


def classes(formula):
    """Independent classes of Fourier supports, grouped by cardinality."""
    triples = [sum(1 << (abs(l)-1) for l in c) for c in formula]
    all_terms = {u for t in triples for u in nonempty_subsets(t)}
    result = []
    for size in (1,2,3):
        groups, used = [], []
        for u in sorted(v for v in all_terms if v.bit_count()==size):
            conflict = u
            if size == 1:
                for t in triples:
                    if t & u:
                        conflict |= t
            j = next((i for i,v in enumerate(used) if not v & conflict),len(used))
            if j == len(used):
                groups.append([])
                used.append(0)
            groups[j].append(u)
            used[j] |= u
        result.extend(groups)
    return result


def nonempty_subsets(t):
    s=t
    while s:
        yield s
        s=(s-1)&t


def parity_response(poly, groups, n):
    """Set one class of parities favorably and derandomize remaining signs."""
    def weight(group):
        return sum(abs(poly.get(s,0)) for s in group)
    chosen = max(groups,key=weight)
    substitutions = {}
    for s in chosen:
        pivot = s & -s
        substitutions[pivot] = (s ^ pivot, 1 if poly.get(s,0) >= 0 else -1)
    reduced = defaultdict(int)
    for s,c in poly.items():
        for pivot,(rest,sgn) in substitutions.items():
            if s & pivot:
                s ^= pivot | rest
                c *= sgn
        reduced[s] += c
    assert reduced[0] == weight(chosen)
    word = maximize_conditional(reduced,n)
    for pivot,(rest,sgn) in substitutions.items():
        if ((word & rest).bit_count() & 1) ^ (sgn < 0):
            word |= pivot
    return word


def answer(formula, weights, groups, n, use_cubic=True):
    poly = score_poly(formula,weights)
    options = [parity_response(poly,groups,n)]
    if use_cubic:
        options.append(cubic_response(poly,n))
    def cost(word):
        return sum(weights[j] for j in missed(formula,word))
    return min(options,key=cost)


def damage_list(formula, k, r=3, alpha=None, use_cubic=True):
    """Produce K assignments with a specified local fault on every missed clause.

    r=3 is the signed exact-one construction. r=1 is the pinned XOR construction.
    The latter is a list of potentially partial masks and is not one certificate.
    """
    if r not in (1,3) or k<=0:
        raise ValueError("use r in {1,3} and k positive")
    n = validate(formula)
    if alpha is None:
        alpha = anchor(formula)
    extra = set(missed(formula,alpha))
    loads = [[0]*(r+int(j in extra)) for j in range(len(formula))]
    groups = classes(formula)
    s = r*len(formula)+len(extra)
    h = isqrt((k-1)//s.bit_length())+1
    words = []
    errors = []
    cache = {}
    for i in range(k):
        mins = [min(v) for v in loads]
        unique = {a-min(mins) for a in mins}
        if len(unique) == 1:
            weights = [1]*len(formula)
        else:
            lo,hi = min(mins),max(mins)
            weights = [(h+1)**(a-lo)*h**(hi-a) for a in mins]
        key = tuple(weights)
        if key not in cache:
            candidate = answer(formula, weights, groups, n, use_cubic)
            def cost(word):
                return sum(weights[j] for j in missed(formula,word))
            cache[key] = min((candidate,alpha),key=cost)
        word = cache[key]
        local = {}
        for j in missed(formula,word):
            t = loads[j].index(mins[j])
            loads[j][t] += 1
            local[j] = t
        words.append(word)
        errors.append(local)
        if not local:
            # One successful response gives a constant solution.
            words = [word]*k
            errors = [{} for _ in range(k)]
            loads = [[0]*len(v) for v in loads]
            break
    return dict(words=words, faults=errors, loads=loads, alpha=alpha,
                s=s, r=r, h=h, J=len(groups), w=max(map(max,loads)))


def signed_transfer(formula,k,use_cubic=True):
    """Compile the list into a real fixed-support transfer. No supplied solution."""
    import anchored as e
    inst = e.compile_formula(formula,k=k)
    def packed(x):
        return sum(b << (v-1) for v,b in x.items())
    plan = damage_list(formula,k,3,packed(inst["alpha"]),use_cubic)
    words = [{v:literal(v,x) for v in inst["vs"]} for x in plan["words"]]
    table, supports = e.realize(inst,words)
    assert max(map(len,supports)) == plan["w"]
    return inst,table,supports,plan
