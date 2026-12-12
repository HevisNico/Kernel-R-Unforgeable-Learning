#!/usr/bin/env python3
"""Finite checks for the derived-word control and masked verification.

Only Python's standard library. The asymptotic circuit counting arguments
are proved in the accompanying note, not measured by this script.
"""
import itertools as it
import json
from pathlib import Path


def parity(p):
    return sum(p[i] > p[j] for i in range(len(p)) for j in range(i+1,len(p))) % 2


def compose(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


class Group:
    def __init__(self, elems, identity, mul):
        self.elems = tuple(elems)
        idx = {x:i for i,x in enumerate(self.elems)}
        self.e = idx[identity]
        self.mul = [[idx[mul(a,b)] for b in self.elems] for a in self.elems]
        self.inv = [row.index(self.e) for row in self.mul]
        self.q = len(self.elems)
        self.com = [[self.mul[self.mul[self.mul[a][b]][self.inv[a]]][self.inv[b]] for b in range(self.q)] for a in range(self.q)]
    def product(self, values):
        p = self.e
        for x in values:
            p = self.mul[p][x]
        return p
    def derived(self, subset):
        generators = {self.com[a][b] for a in subset for b in subset}
        known = {self.e}
        todo = [self.e]
        while todo:
            a = todo.pop()
            for b in generators:
                x = self.mul[a][b]
                if x not in known:
                    known.add(x)
                    todo.append(x)
        return known
    def derived_orders(self, d):
        cur = set(range(self.q)); sizes = [len(cur)]
        for _ in range(d):
            cur = self.derived(cur)
            sizes.append(len(cur))
        return sizes


def delta(G, xs):
    assert len(xs) and len(xs) & (len(xs)-1) == 0
    if len(xs)==1:
        return xs[0]
    h=len(xs)//2
    return G.com[delta(G,xs[:h])][delta(G,xs[h:])]


def main():
    A = Group([p for p in it.permutations(range(5)) if parity(p)==0], tuple(range(5)), compose)
    q=A.q; d=6
    assert q==60
    preimages={}
    for x,y in it.product(range(q), repeat=2):
        preimages.setdefault(A.com[x][y],(x,y))
    assert len(preimages)==q
    def make_delta(r,target):
        if r==0:
            return [target]
        x,y=preimages[target]
        return make_delta(r-1,x)+make_delta(r-1,y)
    u,v=next((x,y) for x,y in it.product(range(q),repeat=2) if A.mul[x][y]!=A.mul[y][x])
    x,y=A.mul[u][v], A.mul[v][u]
    probes=[]; chain=[]
    for r in range(d):
        h=next(h for h in range(q) if A.com[x][h]!=A.com[y][h])
        branch=make_delta(r,h)
        assert len(branch)==2**r and delta(A,branch)==h
        probes+=branch
        x,y=A.com[x][h],A.com[y][h]
        chain.append({'stage':r+1,'h':h,'left':x,'right':y})
    assert len(probes)==2**d-1
    phi=[delta(A,[x]+probes) for x in range(q)]
    assert phi[A.mul[u][v]] != phi[A.mul[v][u]]
    assert phi[A.e]==A.e
    g=next(g for g in range(q) if phi[g]!=phi[A.e])

    n=6; k=4
    scopes=list(it.permutations(range(n),k))
    assignments=[[A.e]*n]
    for i in range(n):
        w=[A.e]*n; w[i]=g; assignments.append(w)
    for i,j in it.combinations(range(n),2):
        w=[A.e]*n; w[i]=u; w[j]=v; assignments.append(w)
    signatures=[tuple(phi[A.product(w[i] for i in s)] for w in assignments) for s in scopes]
    assert len(set(signatures))==len(scopes)==360

    C=Group(range(60),0,lambda a,b:(a+b)%60)
    S=Group(list(it.product(list(it.permutations(range(3))),range(10))), (tuple(range(3)),0),lambda a,b:(compose(a[0],b[0]),(a[1]+b[1])%10))
    A4=Group(list(it.product([p for p in it.permutations(range(4)) if parity(p)==0],range(5))), (tuple(range(4)),0),lambda a,b:(compose(a[0],b[0]),(a[1]+b[1])%5))
    D=Group(list(it.product(range(5),range(2),range(6))), (0,0,0),lambda a,b:((a[0]+(-1)**a[1]*b[0])%5,(a[1]+b[1])%2,(a[2]+b[2])%6))
    twin_results={}
    for name,G in [('C60',C),('S3xC10',S),('A4xC5',A4),('D5xC6',D)]:
        assert G.q==q
        vals=[delta(G,[x]+probes) for x in range(q)]
        sizes=G.derived_orders(d)
        assert all(v==G.e for v in vals) and sizes[-1]==1
        twin_results[name]={'derived_orders':sizes,'fixed_probe_phi_values':len(set(vals)),'all_identity':True}

    # An arbitrary native binary gate can pack a validity flag and a mask bit.
    # Four designated alphabet symbols suffice; encode(flag,mask)=2*flag+mask.
    def pack(flag,mask): return 2*int(flag)+int(mask)
    def unpack(x): return x//2,x%2
    def cmp(a,b): return pack(a==b,a%2)
    def combine(a,b):
        f,x=unpack(a); g,y=unpack(b)
        return pack(f&g,x^y)
    for a,b in it.product(range(q),repeat=2):
        assert unpack(cmp(a,b))==(int(a==b),a%2)
    # For 8 checks, exhaust all 4^8 combinations of validity and mask bits.
    # These are possible inputs to the aggregation network independently of
    # whether an arbitrary host realizes every off-image validity pattern.
    def fold(vals):
        vals=list(vals)
        while len(vals)>1:
            vals=[combine(vals[i],vals[i+1]) for i in range(0,len(vals),2)]
        return vals[0]
    cases=0
    for vals in it.product(range(4),repeat=8):
        bits=[unpack(v) for v in vals]
        assert unpack(fold(vals))==(int(all(f for f,x in bits)),sum(x for f,x in bits)%2)
        cases+=1
    good_pair_outputs={(x,y,unpack(combine(pack(1,x),pack(1,y)))[1]) for x,y in it.product(range(2),repeat=2)}
    assert {z for x,y,z in good_pair_outputs}=={0,1}
    for x in range(2): assert {z for a,b,z in good_pair_outputs if a==x}=={0,1}
    for y in range(2): assert {z for a,b,z in good_pair_outputs if b==y}=={0,1}

    result={
        'A5':{'order':q,'commutator_image_size':len(preimages),'derived_orders':A.derived_orders(d),
              'depth':d,'probe_labels':probes,'probe_permutations':[A.elems[x] for x in probes],
              'probe_chain':chain,'u':u,'v':v,'support_probe_g':g,'phi':phi,
              'phi_image_size':len(set(phi)),'ordered_scopes':len(scopes),'signature_probes':len(assignments),
              'distinct_wrapped_signatures':len(set(signatures))},
        'solvable_twins':twin_results,
        'masked_verifier':{'comparison_cases':q*q,'aggregation_cases':cases,
                           'good_aggregation_table':sorted(good_pair_outputs),
                           'valid_aggregation_nonconstant_and_not_unary':True}}
    out=Path(__file__).with_name('Kernel-R-increment-27-derived-word-and-masking-results.json')
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'A5_commutators':len(preimages),'wrapped_distinct_scopes':len(set(signatures)),
                      'phi_image_size':len(set(phi)),'twins':twin_results,
                      'masked_comparisons':q*q,'masked_aggregations':cases},indent=2))
    print(out)


if __name__=='__main__': main()
