"""Transfer solutions using bounded-width resolution. Only interpret an orientation under the unique-branch promise."""
from collections import defaultdict, deque
from itertools import product, combinations
import json
import sys


def normalize(row):
    c = frozenset(row)
    if any(-l in c for l in c):
        return None
    return tuple(sorted(c, key=abs))


def branches(clauses, mark):
    if type(mark) is not int or mark < 1:
        raise ValueError('Expected a positive mark')
    result = [set(), set()]
    for row in clauses:
        if len(row) > 3 or any(type(a) is not int or not a for a in row):
            raise ValueError('Expected at most three nonzero signed integers per clause')
        c = normalize(row)
        if c is None:
            continue
        for b in (0,1):
            if (mark if b else -mark) not in c:
                result[b].add(tuple(l for l in c if abs(l)!=mark))
    return [sorted(r,key=lambda c:(len(c),c)) for r in result]


def raw_union(clauses,mark):
    """Decide OR closure of the paired damage image."""
    sides = branches(clauses,mark)
    occ = set().union(*(set(row) for side in sides for row in side))
    pair = next((v for v in sorted(occ) if -v in occ),None)
    if pair is not None:
        return {'stable':False,'conflict':abs(pair)}
    supports = {frozenset(map(abs,c)) for side in sides for c in side if c}
    for S in sorted(supports,key=lambda s:tuple(sorted(s))):
        if not any(all(i not in U or S<=U for U in supports) for i in S):
            return {'stable':False,'unsupported_set': sorted(S)}
    return {'stable':True,'empty_clause':[() in side for side in sides]}


def subsumed(c, known):
    return any(s in known for k in range(len(c)+1) for s in combinations(c,k))


def closure(source, width):
    """Saturate without explicit weakening. A known subclause suffices."""
    if type(width) is not int or width < 3:
        raise ValueError('Expected integer width >= 3')
    known, queue, by_lit = set(source), deque(source), defaultdict(list)
    while queue and () not in known:
        c = queue.popleft()
        for a in c:
            left = set(c)-{a}
            for d in by_lit[-a]:
                r = left.union(d)
                r.remove(-a)
                if len(r)>width:
                    continue
                e = normalize(r)
                if e is not None and not subsumed(e, known):
                    known.add(e)
                    queue.append(e)
            by_lit[a].append(c)
    return known


def tables(target, known, policy="xor"):
    """List local choices whose pulled-back clause has a certificate."""
    if policy not in ("xor","one","zero"):
        raise ValueError("Unknown policy")
    out = []
    for c in target:
        domain = tuple(map(abs,c))
        allowed = set()
        for s in product((0,1), repeat=len(c)):
            if policy == "xor":
                translated = tuple(-l if b else l for l,b in zip(c,s))
            else:
                bit = int(policy == "one")
                if any(b and (l>0)==bit for l,b in zip(c,s)):
                    allowed.add(s)
                    continue
                translated = tuple(l for l,b in zip(c,s) if not b)
            if subsumed(translated,known):
                allowed.add(s)
        out.append((domain, allowed))
    return out


def valid(tabs, flips):
    return all(tuple(int(v in flips) for v in dom) in allowed for dom,allowed in tabs)


def forbidden(tabs):
    """Find each table's prime implicates by enumerating local projections."""
    clauses = set()
    for dom, allowed in tabs:
        local = set()
        for dims in range(len(dom)+1):
            for idx in combinations(range(len(dom)),dims):
                values = {tuple(row[j] for j in idx) for row in allowed}
                for word in product((0,1),repeat=dims):
                    if word in values:
                        continue
                    c = tuple(-dom[j] if b else dom[j] for j,b in zip(idx,word))
                    if not subsumed(c,local):
                        local.add(c)
        clauses.update(local)
    return sorted(clauses, key=lambda c:(len(c),c))


def two_sat(clauses):
    """Find strongly connected components in two iterative passes."""
    if () in clauses:
        return None
    graph, rev = defaultdict(list), defaultdict(list)
    nodes = set()
    for c in clauses:
        if not 1<=len(c)<=2:
            raise ValueError("Expected 2-CNF")
        a,b = c[0],c[-1]
        for x,y in ((-a,b),(-b,a)):
            graph[x].append(y)
            rev[y].append(x)
            nodes.update((x,y))
    seen, order = set(), []
    for s in sorted(nodes):
        if s in seen:
            continue
        stack=[(s,False)]
        while stack:
            v, post = stack.pop()
            if post:
                order.append(v)
            elif v not in seen:
                seen.add(v)
                stack.append((v,True))
                stack.extend((u,False) for u in graph[v] if u not in seen)
    comp = {}
    for i, s in enumerate(reversed(order)):
        if s in comp:
            continue
        stack = [s]
        comp[s] = i
        while stack:
            v = stack.pop()
            for u in rev[v]:
                if u not in comp:
                    comp[u] = i
                    stack.append(u)
    if any(comp[v]==comp[-v] for v in nodes):
        return None
    true = {v for v in nodes if v>0 and comp[v]>comp[-v]}
    if not all(any((abs(l) in true)==(l>0) for l in c) for c in clauses):
        raise ArithmeticError('Invalid 2-CNF assignment')
    return true


def gauge(cnf):
    """s_i = t_i XOR g_i. Allow at most one negative t literal per clause."""
    return two_sat([(-a,-b) for c in cnf for a,b in combinations(c,2)])


def prune(tabs,g):
    """Find the greatest renamed mask assuming OR-closed tables."""
    active = {i for dom,_ in tabs for i in dom}
    while True:
        before = len(active)
        for dom, allowed in tabs:
            permitted = [{i for i,b in zip(dom,s) if b ^ (i in g)} for s in allowed]
            local = [r for r in permitted if r <= active]
            if not local:
                return None
            largest = set().union(*local)
            if largest not in local:
                raise ArithmeticError('Table is not closed under union')
            active.difference_update(set(dom)-largest)
        if len(active)==before:
            return active ^ g


def search(tabs):
    if valid(tabs,set()):
        return 'identity',set()
    cnf = forbidden(tabs)
    if () in cnf:
        return 'impossible_table',None
    g = gauge(cnf)
    if g is not None:
        mask = prune(tabs,g)
        return ('signed_union' if mask is not None else 'impossible_union'),mask
    if all(len(c)<=2 for c in cnf):
        mask = two_sat(cnf)
        return ('2sat' if mask is not None else 'impossible_2sat'),mask
    # Keep all variables in ternary scopes unchanged.
    # Every remaining clause has at most two literals.
    frozen = {i for dom,_ in tabs if len(dom)==3 for i in dom}
    binary = [tuple(l for l in c if abs(l) not in frozen) for c in cnf
              if not any(l<0 and -l in frozen for l in c)]
    restricted = two_sat(binary)
    if restricted is not None:
        return 'freeze_triples',restricted
    # Try fixing one variable per ternary clause to zero.
    # This may lose solutions, so failure means unknown.
    if two_sat([c for c in cnf if len(c)<=2]) is None:
        return 'impossible_binary',None
    fixed = {abs(c[0]) for c in cnf if len(c)==3}
    reduced = [tuple(l for l in c if abs(l) not in fixed) for c in cnf
               if not any(l<0 and -l in fixed for l in c)]
    mask = two_sat(reduced)
    return ('partial_freeze' if mask is not None else 'unknown'),mask


def direction(source, target, width, policy="xor", known=None):
    if known is None:
        known = closure(source,width)
    rejected = () in known
    out = {'stored_clauses':len(known),'refutation':rejected}
    if rejected:
        return dict(out,method='refutation',inclusion=True,mask=None)
    tabs = tables(target,known,policy)
    how,mask = search(tabs)
    if mask is not None and not valid(tabs,mask):
        raise ArithmeticError("Invalid mask")
    return dict(out,method=how,inclusion=mask is not None,
                mask=None if mask is None else sorted(mask))


def compare(clauses,mark,width=3):
    sides=branches(clauses,mark)
    report=[direction(sides[b],sides[1-b],width) for b in (0,1)]
    possible=[b for b in (0,1) if not report[b]['inclusion']]
    return {'raw_union':raw_union(clauses,mark),
            'orientation':possible[0] if len(possible)==1 else None,
            'width':width,'from_0':report[0],'from_1':report[1]}


def pure_transfer(target,known):
    """Make all pure target literals true simultaneously."""
    lits={l for c in target for l in c}
    pure={l for l in lits if -l not in lits}
    ok=all(pure.intersection(c) or subsumed(c,known) for c in target)
    return dict(inclusion=ok, signed_values=sorted(pure,key=abs) if ok else None)


def extended(clauses,mark,width=3):
    """Try three uniform policies and a pure-literal assignment."""
    sides=branches(clauses,mark)
    report=[]
    for b in (0,1):
        known=closure(sides[b],width)
        report.append({p:direction(sides[b],sides[1-b],width,p,known)
                       for p in ('xor','one','zero')})
        report[-1]['pure']=pure_transfer(sides[1-b],known)
    possible=[b for b in (0,1) if not any(r['inclusion'] for r in report[b].values())]
    return {'orientation':possible[0] if len(possible)==1 else None,
            'width':width,'from_0':report[0],'from_1':report[1]}


if __name__=='__main__':
    fn = extended if "--extended" in sys.argv else compare
    print(json.dumps(fn(**json.load(sys.stdin)),indent=2))
