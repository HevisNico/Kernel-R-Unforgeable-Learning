"""Public prefix tests on scrambled addition networks. Python 3.10+.

Run without arguments for the tests, with --large for the large examples,
or with file.cnf [signed_j0 signed_j1 signed_j2 signed_j3] for DIMACS.
Only the four interface literals must be named, least significant bit first.
On unknown formats the solver may abstain. A retained index need not be live
outside the network family. No SAT oracle or external package is used.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd, lcm
import itertools
import json
import random
import sys


class Unsupported(Exception):
    pass


def need(condition, reason):
    if not condition:
        raise Unsupported(reason)


def truth(lit, bit):
    return bit if lit > 0 else 1-bit


def literal(v, value):
    return v if value else -v


def add_lit(row, lit, coeff):
    if lit < 0:
        row[0] = row.get(0,0) + coeff
        coeff = -coeff
    row[abs(lit)] = row.get(abs(lit),0) + coeff


def clean(row):
    return {x:c for x,c in row.items() if c}


def primitive(row):
    row = clean(row)
    div = gcd(*row.values())
    if not row:
        return {}
    return {x:c//div for x,c in row.items()}


def degree_columns(rows, drop=()):
    where = defaultdict(list)
    for i, row in enumerate(rows):
        for v,c in row.items():
            if v and v not in drop:
                where[v].append((i,c))
    return where


def contract(rows, private, uses=None):
    """Integer cancellation along columns occurring in exactly two distinct rows."""
    uses = degree_columns(rows) if uses is None else uses
    links = [[] for _ in rows]
    for v in private:
        need(len(uses[v]) == 2, 'private wire does not occur twice')
        (i,a),(j,b) = uses[v]
        links[i].append((j,-a,b))
        links[j].append((i,-b,a))
    weights = {}
    out = []
    for i in range(len(rows)):
        if i in weights:
            continue
        queue = [i]
        weights[i] = Fraction(1)
        for u in queue:
            for v,a,b in links[u]:
                w = weights[u]*a/b
                if v in weights:
                    need(w == weights[v], 'inconsistent cancellation around a cycle')
                else:
                    weights[v] = w
                    queue.append(v)
        denom = 1
        for u in queue:
            denom = lcm(denom, weights[u].denominator)
        row = Counter()
        for u in queue:
            w = int(weights[u]*denom)
            for k,c in rows[u].items():
                row[k] += w*c
        row = primitive(row)
        need(not any(k in private for k in row), 'column survived contraction')
        if row:
            out.append(row)
    return out


class Sets:
    def __init__(self):
        self.parent = {}
        self.size = {}
    def find(self,x):
        a = self.parent
        if x not in a:
            a[x] = x
            self.size[x] = 1
        while a[x] != x:
            a[x] = a[a[x]]
            x = a[x]
        return x
    def union(self,x,y):
        x,y = self.find(x),self.find(y)
        if x != y:
            if self.size[x] < self.size[y]:
                x,y = y,x
            self.parent[y] = x
            self.size[x] += self.size[y]


@lru_cache(maxsize=32)
def cube_masks(n):
    full = (1 << (1<<n))-1
    ones = [sum(1<<j for j in range(1<<n) if (j>>i)&1) for i in range(n)]
    return full, ones


def forced_blocks(clauses, limit=9):
    """Learn pins only by exhaustive local truth tables on small components."""
    seen, groups = set(), Sets()
    for c in clauses:
        for i,j in combinations(sorted(map(abs,c)),2):
            key = i,j
            if key in seen:
                groups.union(i,j)
            else:
                seen.add(key)
    del seen
    parts = defaultdict(list)
    for v in groups.parent:
        r = groups.find(v)
        if groups.size[r] <= limit:
            parts[r].append(v)
    lookup = {v:r for r,arr in parts.items() for v in arr}
    local = defaultdict(list)
    for c in clauses:
        r = lookup.get(abs(c[0]))
        if r is not None and all(lookup.get(abs(lit)) == r for lit in c):
            local[r].append(c)
    fixed = {}
    for r,atoms in local.items():
        vs = parts[r]
        full,masks = cube_masks(len(vs))
        vec = dict(zip(vs,masks))
        live = full
        for c in atoms:
            accept = 0
            for v in c:
                accept |= vec[v] if v>0 else full ^ vec[-v]
            live &= accept
        need(live, 'empty block')
        for v in vs:
            if not (live & vec[v]):
                fixed[v] = 0
            elif (live & vec[v]) == live:
                fixed[v] = 1
    return fixed


def strip_layer(clauses, ports):
    """Recover the clauses behind private forced blocks and ternary selectors."""
    fixed = forced_blocks(clauses)
    need(bool(fixed), 'no forced boundary')
    reduced = []
    for c in clauses:
        if any(abs(z) in fixed and truth(z,fixed[abs(z)]) for z in c):
            continue
        new = tuple(z for z in c if abs(z) not in fixed)
        need(new, 'conflicting local pins')
        reduced.append(new)
    reduced.extend((literal(abs(z),fixed[abs(z)]),) for z in ports if abs(z) in fixed)
    if not any(len(c)==2 for c in reduced):
        return reduced,len(fixed),0
    uses = defaultdict(list)
    for i,c in enumerate(reduced):
        for z in c:
            uses[abs(z)].append(i)
    taken, resolved = set(), []
    keep = set(map(abs,ports))
    for k,c in enumerate(reduced):
        if len(c)!=3:
            continue
        arms = []
        for t in c:
            if abs(t) in keep or len(uses[abs(t)])!=2:
                break
            a,b = uses[abs(t)]
            arm = a if b==k else b
            pair = reduced[arm]
            if len(pair)!=2 or -t not in pair:
                break
            arms.append((arm,next(v for v in pair if v!=-t)))
        if len(arms)==3 and len(set(a for a,_ in arms))==3:
            need(not any(a in taken for a,_ in arms), 'coupled selectors')
            clause = tuple(v for a,v in arms)
            need(len(set(map(abs,clause)))==3, 'repeated variable after projection')
            resolved.append(clause)
            taken.update([k]+[a for a,_ in arms])
    return [c for i,c in enumerate(reduced) if i not in taken]+resolved,len(fixed),len(resolved)


def triples(clauses):
    tables = {}
    units = []
    for c in clauses:
        if len(c)==1:
            units.append(c[0])
            continue
        need(len(c)==3, 'not a ternary table')
        order = sorted(c,key=abs)
        ids = tuple(map(abs,order))
        pattern = (order[0]<0)+2*(order[1]<0)+4*(order[2]<0)
        tables[ids] = tables.get(ids,255) & ~(1<<pattern)
    return tables,units


@lru_cache(maxsize=256)
def classify(mask):
    vals = [v for v in range(8) if mask>>v&1]
    if not vals:
        return ('unknown',)
    counts = [sum((v>>i)&1 for v in vals) for i in range(3)]
    for i,c in enumerate(counts):
        if c in (0,len(vals)):
            return ('pin',i,int(c!=0))
    if len(vals)==4:
        if len({v.bit_count()%2 for v in vals})==1:
            return ('xor',vals[0].bit_count()%2)
        for i,j in combinations(range(3),2):
            parities = {((v>>i)^(v>>j))&1 for v in vals}
            if len(parities)==1:
                return ('copy',i,j,parities.pop())
        rare = [i for i in range(3) if counts[i] in (1,3)]
        if len(rare)==1:
            k = rare[0]
            m = next(v for v in vals if (v>>k)&1 == int(counts[k]==1))
            if len({v & ~(1<<k) for v in vals})==4:
                return ('and',k,m)
    if len(vals)==3:
        signs = tuple(int(c==1) for c in counts)
        if all(sum(((v>>i)&1)==signs[i] for i in range(3))==1 for v in vals):
            return ('one',signs)
    return ('unknown',)


def addition_rows(tables, units, ports):
    """Recognize local *relations* up to permutation and complementation."""
    pairs, copies, exact = {}, [], []
    outputs, rows, used = set(), [], set()
    for ids,t in tables.items():
        kind,*args = classify(t)
        if kind=='xor':
            for a,b in combinations(ids,2):
                k = a,b
                pairs[k] = ids if k not in pairs else None
        elif kind=='copy':
            i,j,flip = args
            copies.append((ids[i],ids[j],flip))
        elif kind=='one':
            exact.append((ids,args[0]))
        elif kind!='and':
            raise Unsupported('unrecognized three-wire relation')
    for ids,t in tables.items():
        kind,*args = classify(t)
        if kind!='and':
            continue
        k,m = args
        i,j = [t for t in range(3) if t!=k]
        x,y,c = ids[i],ids[j],ids[k]
        other = pairs.get((x,y))
        need(other is not None and other not in used, 'ambiguous half adder')
        used.add(other)
        s = next(a for a in other if a not in (x,y))
        need(s not in outputs and c not in outputs and c!=s, 'repeated adder output')
        outputs.update((s,c))
        a,b = (m>>i)&1,(m>>j)&1
        # The rare carry assignment has normalized sum bit zero.
        sum_zero = classify(tables[other])[1]^a^b
        row = {}
        for lit,weight in [(literal(x,a),1),(literal(y,b),1),
                           (literal(s,1-sum_zero),-1),(literal(c,(m>>k)&1),-2)]:
            add_lit(row,lit,weight)
        rows.append(clean(row))
    need(used and len(used)==sum(classify(t)[0]=='xor' for t in tables.values()),
         'unpaired parity table')
    merged = set()
    for vs,signs in exact:
        new = set(vs)-outputs
        need(len(new)==1 and not (new & merged), 'ambiguous carry union')
        merged.update(new)
        row = {0:-1}
        for v,b in zip(vs,signs):
            add_lit(row,literal(v,b),1)
        rows.append(clean(row))
    outputs.update(merged)
    adj = defaultdict(list)
    for x,y,flip in copies:
        if x in outputs or y in outputs:
            need(x in outputs and y in outputs,'output copied onto primary input')
            row = {x:1}
            add_lit(row,literal(y,1-flip),-1)
            rows.append(clean(row))
        else:
            adj[x].append((y,flip))
            adj[y].append((x,flip))
    alias = {}
    for x in adj:
        if x in alias:
            continue
        alias[x]=x
        q = [x]
        for u in q:
            for v,flip in adj[u]:
                rep = -alias[u] if flip else alias[u]
                if v in alias:
                    need(alias[v]==rep,'inconsistent copy')
                else:
                    alias[v] = rep
                    q.append(v)
    need(not any(abs(z) in outputs or abs(z) in alias for z in ports), 'interface is internal')
    fixed = {}
    for z in units:
        if abs(z) in outputs:
            row = {0:-1}
            add_lit(row,z,1)
            rows.append(clean(row))
        else:
            rep = alias.get(abs(z),abs(z))*(1 if z>0 else -1)
            need(fixed.get(abs(rep),int(rep>0))==int(rep>0),'conflicting units')
            fixed[abs(rep)] = int(rep>0)
    need(not any(abs(z) in fixed for z in ports),'pinned interface')
    for i,row in enumerate(rows):
        result = {0:row.get(0,0)}
        for v,c in row.items():
            if not v:
                continue
            rep = alias.get(v,v)
            if abs(rep) in fixed:
                result[0] += c*truth(rep,fixed[abs(rep)])
            else:
                add_lit(result,rep,c)
        rows[i] = clean(result)
    return contract(rows,outputs),len(used)


def bundles(rows,ports):
    pset = set(map(abs,ports))
    columns = degree_columns(rows,pset)
    pairs = defaultdict(list)
    for v,inc in columns.items():
        if len(inc)==2:
            pairs[tuple(sorted(i for i,c in inc))].append(v)
        else:
            need(len(inc)==1,'wire joining more than two vertex rows')
    internal = {v for vs in pairs.values() if len(vs)>=2 for v in vs}
    shared = {vs[0] for vs in pairs.values() if len(vs)==1}
    totals = contract(rows,internal,columns)
    constraints = []
    for row in totals:
        mod = gcd(*(c for v,c in row.items() if v and v not in pset and v not in shared))
        need(mod>1,'no usable quotient divisor')
        offset = row.get(0,0)
        b = []
        for lit in ports:
            value = row.get(abs(lit),0)
            if lit<0:
                offset += value
                value = -value
            b.append(value)
        constraints.append(({v:c for v,c in row.items() if v in shared},offset,b,mod))
    return constraints,len(pairs),len(internal),len(shared)


def common_total(constraints):
    need(len(constraints)==2,'expected a pair of totals')
    (A,c,b,p),(D,f,g,q) = constraints
    need(A and all(abs(v)==1 for v in A.values()),'non-unit counter')
    sign = 1 if A==D else -1 if D=={x:-v for x,v in A.items()} else 0
    need(sign,'unmatched counters')
    shift = sum(v<0 for v in A.values())
    def row(k,c,b,p):
        return ([(k*v)%p for v in b],(shift-k*c)%p,p)
    eqs = [row(1,c,b,p),row(sign,f,g,q)]
    ok = {}
    for j in range(16):
        res = [(rhs-sum(aj*((j>>i)&1) for i,aj in enumerate(coef)))%mod
               for coef,rhs,mod in eqs]
        good = [w for w in range(len(A)+1) if w%p==res[0] and w%q==res[1]]
        if good:
            ok[j] = good
    return ok,eqs


def rank(vs):
    basis = {}
    for v in vs:
        while v:
            a = v.bit_length()
            if a not in basis:
                basis[a] = v
                break
            v ^= basis[a]
    return len(basis)


def trace(candidates):
    if not candidates:
        return {}
    masks = []
    for a in range(1,16):
        if len({(i&a).bit_count()%2 for i in candidates})==1 and rank(masks+[a])>len(masks):
            masks.append(a)
    if not masks:
        return {}
    dimension = len(masks)
    for a in range(1,16):
        if rank(masks+[a])>len(masks):
            masks.append(a)
    col = [65535] + [sum(((s>>k)&1)<<s for s in range(16)) for k in range(4)]
    def tbl(a,t):
        return sum((((s&a).bit_count()&1)==t)<<s for s in range(16))
    t = tbl(masks[0],(candidates[0]&masks[0]).bit_count()&1)
    u = tbl(masks[1],(candidates[0]&masks[1]).bit_count()&1)
    v = tbl(masks[2],1)
    gates = [t&u,t&u&v] if dimension>=2 else [t&u,t&v,t&u&v]
    col += gates
    moments = [x&y for i,x in enumerate(col) for y in col[i:]]
    r = rank(moments)
    pattern = 65535^t
    assert pattern and r==(14 if dimension>=2 else 15)
    assert all((pattern&w).bit_count()%2==0 for w in moments)
    exposed = [s for s in range(16) if rank(moments+[1<<s])==r]
    assert set(candidates)<=set(exposed)
    return {'rank':r,'gate_tables':gates,'exposed':exposed,'dependence':pattern}


def solve(clauses,ports=(1,2,3,4),max_layers=None):
    need(len(ports)==4 and len(set(map(abs,ports)))==4 and all(ports),'four distinct interface literals needed')
    need(all(1<=len(c)<=3 and len(set(map(abs,c)))==len(c) and all(c) for c in clauses),
         'provide clauses of one to three distinct nonzero variables')
    steps = []
    if max_layers is None:
        max_layers = len(clauses)
    for level in range(max_layers+1):
        try:
            tables,units = triples(clauses)
            direct = dict((abs(t),int(t>0)) for t in units)
            for ids,t in tables.items():
                what = classify(t)
                if what[0]=='pin':
                    direct[ids[what[1]]] = what[2]
            if all(abs(t) in direct for t in ports):
                j = sum(truth(t,direct[abs(t)])<<i for i,t in enumerate(ports))
                return {'layers':steps,'retained':[j], 'trace':trace([j])}
            rows,count = addition_rows(tables,units,ports)
            constraints,pairs,hidden,m = bundles(rows,ports)
            ok,eqs = common_total(constraints)
            candidates = sorted(ok)
            return {'layers':steps,'half_adders':count,'vertices':len(rows),
                    'internal_edge_bits':hidden,'shared':m,'equations':eqs,
                    'retained':candidates,'weights':ok,'trace':trace(candidates)}
        except Unsupported as exc:
            last = str(exc)
        if level==max_layers:
            break
        try:
            new,n,g = strip_layer(clauses,ports)
        except Unsupported as exc:
            last += ' / '+str(exc)
            break
        if len(new)>=len(clauses):
            break
        steps.append({'pins':n,'projected_clauses':g})
        clauses = new
    return {'status':'abstain','layers':steps,'reason':last,'retained':list(range(16))}


# Test data generation only. The extractor above has no access to witnesses.
class Formula:
    def __init__(self, n):
        self.n, self.clauses = n, []
    def fresh(self):
        self.n += 1
        return self.n
    def fixed(self, b):
        a = self.fresh()
        self.clauses.append((a if b else -a,))
        return a
    def word(self, length, value=None):
        return [self.fresh() if value is None else self.fixed(value >> k & 1)
                for k in range(length)]
    def table(self, x, y, op):
        assert x != y
        z = self.fresh()
        for a,b,c in itertools.product((0,1), repeat=3):
            if op(a,b) != c:
                self.clauses.append(tuple(-v if d else v
                                          for v,d in zip((x,y,z),(a,b,c))))
        return z
    def half(self, x, y):
        return self.table(x,y,lambda a,b:a^b), self.table(x,y,lambda a,b:a&b)
    def add(self, x, y):
        out, carry = [], None
        for i in range(max(len(x), len(y))):
            terms = [z[i] for z in (x,y) if i < len(z)]
            if carry is not None:
                terms.append(carry)
            if len(terms) == 1:
                out.append(terms[0])
                carry = None
            else:
                s, carry = self.half(*terms[:2])
                if len(terms) == 3:
                    s, c = self.half(s, terms[2])
                    carry = self.table(carry, c, lambda a,b:a+b)
                out.append(s)
        if carry is not None:
            out.append(carry)
        return out
    def multiple(self, modulus, width):
        # Distinct coordinates at each half adder. Copies are constrained equal.
        q = self.word(width)
        parts = []
        for k in range(modulus.bit_length()):
            if (modulus >> k) & 1:
                part = self.word(k,0) + self.word(width)
                for v,w in zip(q, part[k:]):
                    self.equal_bit(v,w)
                parts.append(part)
        return self.sum_words(parts)
    def sum_words(self, parts):
        while len(parts) > 1:
            parts = [self.add(parts[i],parts[i+1]) for i in range(0,len(parts)-1,2)] + (
                     [parts[-1]] if len(parts)%2 else [])
        return parts[0]
    def equal_bit(self, x,y):
        if x == y:
            return
        aux = self.fresh()
        for sign in (-1,1):
            self.clauses += [(x,-y,sign*aux), (-x,y,sign*aux)]
    def equal(self, a, b):
        for x,y in zip(a,b):
            self.equal_bit(x,y)
        for t in a[len(b):] + b[len(a):]:
            self.clauses.append((-t,))


def paired_cnf(n, p, q, b, j, seed=2, edges=None):
    """Compose the two flow networks as a 3-CNF, leaving j as a witness.
    The parameter j is used only to generate the public charge sums.
    """
    assert p>=16 and q>=16 and n>0 and 0<=j<16
    f = Formula(n+4)
    rng = random.Random(seed)
    if edges is None:
        edges = [(v, (v+1)%n) for v in range(n)]
    for layer, modulus in enumerate((p,q)):
        w = (modulus-1).bit_length()
        charges = [rng.randrange(modulus) for _ in range(n-1)]
        charges.append((b+(0 if layer else j)-sum(charges)) % modulus)
        incoming, outgoing = [[] for _ in range(n)], [[] for _ in range(n)]
        for u,v in edges:
            y = f.word(w)
            outgoing[u].append(y)
            incoming[v].append(y)
        for v,c in enumerate(charges):
            width = (len(outgoing[v])+len(incoming[v])+3).bit_length()
            a = outgoing[v]+[f.word(w,c),f.multiple(modulus,width)]
            if layer and v==0:
                a.append([1,2,3,4])
            h = incoming[v]+[[5+v],f.multiple(modulus,width)]
            f.equal(f.sum_words(a),f.sum_words(h))
    rng.shuffle(f.clauses)
    return f.clauses


GUARD = [
 (1,3,7),(-1,6,7),(3,5,6),(2,-5,6),(1,8,-9),(-1,3,-9),
 (5,7,-8),(-1,-7,8),(-2,8,-9),(-3,8,-9),(1,4,6),(-5,6,-8),
 (4,-8,-9),(-2,-6,9),(-3,5,-8),(3,-5,9),(-1,-3,8),(3,-6,8),
 (1,3,-4),(-6,7,-9),(-3,7,-9),(1,-2,-3),(-3,-5,7),(-1,-4,5),
 (4,-7,-9),(-5,-6,9),(-4,7,8),(2,4,8),(1,-6,-8),(1,6,9),
 (4,-5,9),(1,2,9),(-4,6,8),(1,-4,-7),(-2,4,6),(2,-5,7),
 (-4,-5,6),(1,-5,8),(2,-6,7),(-1,-5,9),(-3,4,8),(-1,5,7),
 (5,-7,9),(3,-6,9),(-2,3,7),(-2,7,9),(-2,3,-6),(3,-4,7),
 (3,6,7),(-1,3,-6),(-1,2,-7),(-4,5,-7),(4,6,-9),(5,-8,9)]


def wrap(clauses):
    """Preserve exactly the projection onto the old variables."""
    largest = max((abs(x) for c in clauses for x in c), default=0)
    fresh = itertools.count(1 + max(4, largest))
    out = []
    def new_guard():
        names = [0]+[next(fresh) for _ in range(9)]
        for clause in GUARD:
            out.append(tuple(names[abs(l)] if l>0 else -names[-l] for l in clause))
        return names[1]
    old = sorted({abs(l) for c in clauses for l in c})
    for clause in clauses:
        if len(clause)!=3 or len(set(map(abs,clause)))!=3:
            raise ValueError('Three distinct variables required.')
        t = [next(fresh) for _ in range(3)]
        out.append(tuple(-v for v in t))
        for literal, ti in zip(clause,t):
            out.append((literal,ti,-new_guard()))
    # Redundant true clauses keep both signs of each original variable frequent.
    for v in old:
        for literal in [v,v,-v,-v]:
            out.append((literal,new_guard(),new_guard()))
    return out


def read_dimacs(path):
    clauses, cur = [], []
    with open(path,encoding='utf-8') as f:
        for line in f:
            if not line.strip() or line.lstrip().startswith(('c','p','%')):
                continue
            for token in line.split():
                v = int(token)
                if v:
                    cur.append(v)
                else:
                    clauses.append(tuple(cur))
                    cur = []
    if cur:
        raise ValueError('Missing terminating 0.')
    return clauses

def scramble(clauses,seed):
    """Random signed renaming, clause order and literal order."""
    rng = random.Random(seed)
    n = max(4, max((abs(v) for c in clauses for v in c), default=0))
    perm = [v if rng.randrange(2) else -v for v in range(1,n+1)]
    rng.shuffle(perm)
    out = []
    for c in clauses:
        arr = [perm[v-1] if v>0 else -perm[-v-1] for v in c]
        rng.shuffle(arr)
        out.append(tuple(arr))
    rng.shuffle(out)
    return out,tuple(perm[:4])


def cube(n):
    return [(v,v^(1<<k)) for v in range(n) for k in range(n.bit_length()-1)
            if not (v>>k)&1]


def check_network(n,p,q,b,index,seed=13,graph=None):
    raw = paired_cnf(n,p,q,b,index,seed=seed,edges=graph)
    cs,ports = scramble(raw,seed+3417)
    size = len(cs)
    del raw
    ans = solve(cs,ports)
    a = (b+index)%p
    expected = [j for j in range(16) if any(w%p==a and
                            (w-b-j)%q==0 for w in range(n+1))]
    assert 'shared' in ans and ans['shared']==n,ans
    assert {t[-1] for t in ans['equations']}=={p,q},ans
    assert expected==ans['retained'],(expected,ans)
    if len(expected)==1:
        assert ans['trace']['rank']==14
    return size,ans


def large():
    for args in [(64,83,89,22,9,844,cube(64)),(128,60,91,21,9,64,None)]:
        size,result=check_network(*args)
        print(size, json.dumps(result),flush=True)
    raw = paired_cnf(2,19,23,0,1,7,[(0,1)])
    body = wrap([c for c in raw if len(c)==3])+[c for c in raw if len(c)==1]
    cs,ports = scramble(body,8912)
    del body
    ans=solve(cs,ports)
    print('Masked and signed:',len(cs),json.dumps(ans),flush=True)
    assert ans['retained']==[1] and ans['shared']==2 and ans['trace']['rank']==14


def tests():
    # Keep every requested bit free when it is absent from the clauses.
    assert wrap([]) == [] and len(scramble([], 1)[1]) == 4
    assert all(abs(v) != 4 for c in wrap([(1, 2, 3)]) for v in c)
    assert len(scramble([(1, 2, 3)], 3)[1]) == 4
    base = [(k,5*a,6*b) for k,a,b in product(range(1,5),(-1,1),(-1,1))]
    old=wrap(base)
    assert len(old)==5272
    for seed in range(16):
        for formula in (GUARD,old):
            clauses,p = scramble(formula,800+seed)
            ans = solve(clauses,p)
            assert ans['retained']==[15] and ans['trace']['rank']==14,ans
    print('Guard and 5272-clause mask: 16 signed scrambles each passed.')
    # Enumerate arbitrary Boolean systems with four marked variables.
    rng=random.Random(6315)
    for _ in range(200):
        f = [tuple(literal(j,rng.randrange(2)) for j in rng.sample(range(1,8),3))
             for i in range(rng.randrange(1,30))]
        c,p = scramble(f,rng.getrandbits(30))
        survivors = {a&15 for a in range(128) if all(any(
                      truth(l,(a>>(abs(l)-1))&1) for l in clause) for clause in f)}
        assert survivors<=set(solve(c,p)['retained'])
    print('200 seven-variable checks against full enumeration passed.')
    for j in range(16):
        ans = check_network(4,23,29,0,j,280+j,cube(4))[1]
        assert ans['retained']==([j] if j<=4 else [])
    print('16 small four-vertex tests passed, including impossible charge totals.')
    for j in range(16):
        ans=check_network(16,37,41,1,j,835+j)[1]
        assert ans['retained']==[j]
    print('All 16 live indices recovered from signed 16-vertex cycles.')
    for m in [16,17,19,23,25,27,32,35]:
        for q in (17,24):
            check_network(8,m,q,2,3,m*1000+q,cube(8))
    print('16 more pairs of moduli, including equal and non-prime moduli, passed.')
    for m,n in ((21,16),(18,20),(19,18)):
        size,got=check_network(32,m,n,3,5,m+n)
        assert len(got["retained"])>1
        print('Multiple-candidate check:',m,n,'retained',got['retained'])
    print('All normal tests passed.')


if __name__ == '__main__':
    if not __debug__ and sys.argv[1:] in ([], ['--large']):
        raise SystemExit('Enable assertions to run the finite checks.')
    if len(sys.argv)==1:
        tests()
    elif sys.argv[1]=='--large':
        large()
    else:
        ports = tuple(map(int,sys.argv[2:])) if len(sys.argv)>2 else (1,2,3,4)
        print(json.dumps(solve(read_dimacs(sys.argv[1]),ports),indent=2))
