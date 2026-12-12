"""Coordinatewise Boolean maps at fixed resolution width, Python 3.10+.

A formula is a list of signed disjunctions of length at most three. Variable
IDs start at one. An orientation is conditional on a unique feasible mark.
"""
from collections import defaultdict,deque
from itertools import combinations,product
import json
import sys


def split(clauses,mark):
    if type(mark)!=int or mark<=0:
        raise ValueError("the mark is a positive ID")
    sides=[set(),set()]
    for row in clauses:
        if len(row)>3 or any(type(a)!=int or a==0 for a in row):
            raise ValueError("expected at most three nonzero signed integers")
        c=frozenset(row)
        if any(-l in c for l in c):
            continue
        for b in (0,1):
            if (mark if b else -mark) not in c:
                sides[b].add(frozenset(l for l in c if abs(l)!=mark))
    return sides


def entailed(c,known):
    return any(frozenset(s) in known for i in range(len(c)+1) for s in combinations(c,i))


def saturation(side,width=3):
    if type(width)!=int or width<3:
        raise ValueError("choose a fixed width >= 3")
    known=set(side)
    used=defaultdict(list)
    todo=deque(known)
    while todo and frozenset() not in known:
        c=todo.popleft()
        for p in c:
            for d in used[-p]:
                new=(c|d)-{p,-p}
                # A second complementary pair remains tautological.
                if len(new)>width or any(-l in new for l in new) or entailed(new,known):
                    continue
                known.add(new)
                todo.append(new)
            used[p].append(c)
    return known


def wire(v,b):
    return 2*v-1+b


def lifted(known,target):
    """Emit the exact CNF on the two truth-table bits of each unary map."""
    result=set()
    for clause in target:
        ls=sorted(clause,key=abs)
        for pattern in product((0,1), repeat=len(ls)):
            forbid=frozenset(-abs(l) if bit else abs(l) for l,bit in zip(ls,pattern))
            if not entailed(forbid,known):
                result.add(frozenset((1 if l>0 else -1)*wire(abs(l),bit)
                                     for l,bit in zip(ls,pattern)))
    return result


def certified(known,target,functions):
    """Independent check by direct substitution, without using the lifted CNF."""
    failures=set()
    for c in target:
        out=set()
        for l in c:
            a,b=functions.get(abs(l),(0,1))
            if a==b:
                if a==int(l>0):
                    break
            else:
                out.add(l if not a else -l)
        else:
            if not entailed(out,known):
                failures.add(c)
    return failures


def binary_solution(cnf):
    """Solve a binary CNF by closing each selected implication under reachability."""
    graph=defaultdict(set)
    vs=set()
    for c in cnf:
        if not c:
            return None
        assert len(c)<=2
        a,b=min(c),max(c)
        graph[-a].add(b)
        graph[-b].add(a)
        vs.update(map(abs,c))
    fixed=set()
    for v in sorted(vs):
        if v in fixed or -v in fixed:
            continue
        for z in (-v,v):
            trial=set(fixed)
            stack=[z]
            while stack:
                m=stack.pop()
                if -m in trial:
                    break
                if m not in trial:
                    trial.add(m)
                    stack.extend(graph[m])
            else:
                fixed=trial
                break
        else:
            return None
    assert all(fixed.intersection(c) for c in cnf)
    return {abs(z):int(z>0) for z in fixed}


def solve_one(source,target,width=3):
    known=saturation(source,width)
    if frozenset() in known:
        return dict(ok=True,method="refutation",maps={})
    cnf=lifted(known,target)
    frozen={abs(l) for c in target if len(c)==3 for l in c}
    values={wire(v,b):b for v in frozen for b in (0,1)}
    rest=[]
    for c in cnf:
        if any(values.get(abs(l))==int(l>0) for l in c):
            continue
        rest.append({l for l in c if abs(l) not in values})
    extra=binary_solution(rest)
    if extra is None:
        return dict(ok=False,method="abstain",maps={})
    values.update(extra)
    choices={abs(l) for c in target for l in c}
    maps={v:tuple(values.get(wire(v,b),b) for b in (0,1)) for v in choices}
    assert not certified(known,target,maps)
    return dict(ok=True,method="binary unary-map system",
                maps={v:p for v,p in maps.items() if p!=(0,1)})


def orient(clauses,mark,width=3):
    sides=split(clauses,mark)
    report=[solve_one(sides[b],sides[1-b],width) for b in (0,1)]
    possible=[b for b in (0,1) if not report[b]["ok"]]
    return dict(orientation=possible[0] if len(possible)==1 else None,
                from_0=report[0],from_1=report[1])


def guard(k=4,swap=False,hybrid=False):
    """Common color constraints, plus either disabled exits or two private tests."""
    if k<4:
        raise ValueError("use k at least 4")
    m=-1 if swap else 1
    rows=[]
    top=1
    def fresh():
        nonlocal top
        top+=1
        return top
    objects=[]
    for i in range(k+1):
        d=fresh()
        x=[fresh() for _ in range(k)]
        y=[fresh() for _ in range(k-2)]
        rows.append((d,x[0],y[0]))
        rows.extend((-y[t-1],x[t],y[t]) for t in range(1,k-2))
        rows.append((-y[-1],x[-2],x[-1]))
        rows.extend((-d,-j) for j in x)
        objects.append(x)
        if hybrid:
            z,b,c=fresh(),fresh(),fresh()
            rows.extend([(m,-d,z),(m,-z,b),(m,-b,-d),(m,-b,c)])
            if i==0:
                rows.append((-m,d,b))
            else:
                e=fresh()
                rows.extend([(m,-c,e),(m,-e,z),(-m,z,c),(-m,-z,-c)])
        else:
            rows.append((m,-d))
    for x,xp in combinations(objects,2):
        rows.extend((-a,-b) for a,b in zip(x,xp))
    return dict(clauses=rows,mark=1),top


def pin_module(formula,alpha,k=4):
    """Build the XOR-list family. Includes a private variable for each gated clause."""
    from damage_lists import validate,literal,missed
    n=validate(formula)
    data,top=guard(k)
    pins={top+i:literal(i,alpha) for i in range(1,n+1)}
    nxt=top+n
    blocks=[]
    ys={}
    extra=set(missed(formula,alpha))
    for j,c in enumerate(formula):
        a,b,d=((1 if l>0 else -1)*(top+abs(l)) for l in c)
        if j in extra:
            nxt+=1
            pins[nxt]=0
            ys[j]=nxt
            data["clauses"].extend([(-1,a,nxt),(-nxt,b,d)])
            blocks.append([frozenset([a,nxt]),frozenset([-nxt,b,d])])
        else:
            data["clauses"].append((a,b,d))
            blocks.append([frozenset([a,b,d])])
    data["clauses"].extend((1,v if bit else -v) for v,bit in pins.items())
    return data,dict(base=top,n=n,pins=pins,blocks=blocks,ys=ys)


def mask_for(formula,info,x,faults):
    from damage_lists import literal
    out={info["base"]+v:literal(v,x) for v in range(1,info["n"]+1)}
    for j,y in info["ys"].items():
        out[y]=faults[j] if j in faults else 1-literal(formula[j][0],x)
    return {v for v,b in out.items() if info["pins"][v]!=b}


if __name__=="__main__":
    if "--hybrid" in sys.argv:
        print(json.dumps(guard(hybrid=True)[0],indent=2))
    else:
        print(json.dumps(orient(**json.load(sys.stdin)),indent=2))
