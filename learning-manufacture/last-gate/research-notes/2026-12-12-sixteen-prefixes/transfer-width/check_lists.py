"""Finite checks for the accompanying proofs. Keep Python assertions enabled."""
from random import Random
from itertools import product
import width_lists as tw
from transfer_families import defects, build, extract, optimal, cycle_pairs

F8 = list(product(*[(i,-i) for i in (1,2,3)]))
X8 = [dict(zip((1,2,3),t)) for t in product((0,1), repeat=3)]


def check_rows():
    for a in product((0,1),repeat=3):
        def bad(bits):
            t,b,e,h,u,v,z=bits
            return {i for i,n in enumerate((t+b+1-h,h+e,t+1-a[0]+u,
                        b+1-a[1]+v,e+1-a[2]+z)) if n!=1}
        patterns = [bad(bits) for bits in product((0,1),repeat=7)]
        assert (set() in patterns) == bool(any(a))
        for r in range(5):
            assert bad(tw.private(a,r)) == (set() if any(a) else {r})
    print('Private clause rows: 1024 evaluations and all five error positions passed.')


def check_transfers():
    count = 0
    for k in (3,5,7,9,11,21,23,41,43,85,101):
        for F in (F8,F8[:-1], [(-1,2,-3),(-2,3,4)]):
            rows,pos,s,parts=build(F,k)
            for i,z in enumerate(tw.original_probes(parts)):
                assert defects(rows,z)=={s+i}
                count+=1
            byrows, _, _, pp = build(F,k,bypass=True)
            out = tw.guard_values(pp)
            out[3] = 1
            assert not defects(byrows,out)
            rr, idx, v=tw.signed_system(F,k)
            for i in range(k):
                assert defects(rr,tw.signed_probe(F,idx,v,i))=={5*len(F)+i}
                count+=1
        # The contradictory eight signs give exact optima even off promise.
        stars=[{**X8[0],j:'*'} for j in (1,2,3)]
        Z=tw.cycle(stars+X8*5,2*k)
        rows,_,s,parts=build(F8,k)
        T,A=tw.compile_transfer(rows,s,tw.original_targets(F8,k,Z))
        assert max(map(len,A))==(2*k+42)//43
        for i,z in enumerate(tw.original_probes(parts)):
            assert all(s+i in A[j] for j in defects(rows,T(z)))
        rr,idx,v=tw.signed_system(F8,k)
        T,A=tw.compile_transfer(rr,40,tw.signed_targets(F8,idx,v,tw.cycle(X8,k)))
        assert max(map(len,A))==(k+39)//40
        for i in range(k):
            assert all(40+i in A[j] for j in defects(rr,T(tw.signed_probe(F8,idx,v,i))))
    print(f'Isolated probes: {count}. All bypass targets passed. Both NO-instance optima attained for 11 lengths.')


def raw_tight():
    count=0
    for M in (1,2,4):
        F=[(-3*j-1,-3*j-2,-3*j-3) for j in range(M)]
        for k in (3,5,7,9,17,33):
            rows,pos,s,parts=build(F,k)
            Z=[]
            for i in range(2*k):
                c,b=divmod(i%s,8)
                x={j:0 for j in tw.variables(F)}
                for j in range(3):
                    x[3*c+1+j]='*' if j==b else 1
                Z.append(x)
            targets=list(tw.original_targets(F,k,Z))
            assert all(len(defects(rows,y))==1 for y in targets)
            T,A=tw.compile_transfer(rows,s,targets)
            assert max(map(len,A))==(2*k+s-1)//s
            for z in tw.original_probes(parts):
                x={j:T(z)[a] for j,a in pos.items() if j>0}
                assert any(tw.fails(c,x) for c in F)
                count+=1
            assert extract(F,k,T) is None
            if (M,k)==(1,3):
                # Exhaust every possible source guard word, including several defects.
                for word in product((0,1), repeat=3*k):
                    z=next(tw.original_probes(parts))
                    z.update(zip(sum((list(p) for p in parts),[]),word))
                    for j in defects(rows,T(z)):
                        assert A[j] & defects(rows,z)
    print(f'Raw-decoder obstruction: {count} unsuccessful probes, including the branch transfer extractor. All 512 small guard words passed.')


def check_wild():
    rng=Random(72)
    count=0
    for k in (3,9,17,51):
        F=F8+[(-1,2,4),(1,-4,-3)]
        rows,pos,s,parts=build(F,k)
        for _ in range(25):
            Z=[{j:rng.choice([0,1,0,1,'*']) for j in range(1,5)} for __ in range(2*k)]
            Y=list(tw.original_targets(F,k,Z))
            _,A=tw.compile_transfer(rows,s,Y)
            w=max(map(len,A))
            assert w==max(tw.width(F,Z),max(sum(x[j]=='*' for x in Z) for j in range(1,5)))
            plain=[{j:b if t=='*' else t for j,t in x.items()} for x in Z for b in (0,1)]
            assert tw.error(F,plain)<=13*w
            count+=1
    print(f'Wildcard compilation and two completions: {count} lists passed.')


def joint():
    k=3
    F=F8
    rr,idx,v=tw.signed_system(F,k)
    pr,pairs=cycle_pairs(k)
    TT,A=tw.compile_transfer(rr,40,tw.signed_targets(F,idx,v,X8[:k]))
    # Exhaust all 2^9 cycle-and-pair inputs. Module source bits never enter T.
    count=0
    for w in range(1,k+1):
        maximum=0
        for bits in product((0,1),repeat=3*k):
            x={1:0,**dict(enumerate(bits,2))}
            y,S=optimal(k,w,x)
            z=tw.signed_probe(F,idx,v,0)
            z.update(zip(v,bits))
            assert all(A[j]&defects(rr,z) for j in defects(rr,TT(z)))
            assert all(S[j]&defects(pr,x) for j in defects(pr,y))
            assert max(map(len,A))<=w and max(map(len,S))==w
            maximum=max(maximum,sum((x[a],x[b])!=(y[a],y[b]) for a,b in pairs))
            count+=1
        assert maximum==k-w
    print(f'Joint construction: {count} cycle-and-pair inputs over all feasible widths at K=3 for the eight signs.')


def bias_checks():
    rng=Random(72)
    tests=0
    for M in (1,5,15,16,19,32,63,100):
        n=8
        target={j:rng.randrange(2) for j in range(1,n+1)}
        F=[]
        while len(F)<M:
            c=tuple(j*rng.choice([-1,1]) for j in rng.sample(range(1,n+1),3))
            if not tw.fails(c,target):
                F.append(c)
        colors=tw.greedy_colors(F)
        P=tw.period_size(colors)
        basic=list(tw.period(colors))
        assert len(basic)==P and all(8*sum(tw.fails(c,x) for x in basic)==P for c in F)
        v=tw.margin(F)
        assert v and sum(map(abs,v.values()))<=49*M
        for S in v:
            sign=1 if v[S]>0 else -1
            block=list(tw.period(colors,S,sign))
            assert len(block)==4*P
            for c in F:
                assert 8*sum(tw.fails(c,x) for x in block)==4*P*(1-sign*tw.coefficients(c).get(S,0))
        for k in (3,4*P-1,4*P+1,531,2049):
            b=tw.biased_list(colors,k,v)
            assert (40*tw.width(F,b)-k-9*(4*P)-32)*49*M<=-k
            Z=tw.construct(F,k)
            N=k+5*M
            gain=N-40*tw.width(F,Z)
            assert gain>0 and gain*gain*250000>=N
            if M>=16:
                assert 24500*M*gain>=1225*M*M+k
            tests+=1
    assert tw.margin(F8) is None
    # A full biased period on seven clauses. Verify strict improvement per clause.
    F=F8[:-1]
    v=tw.margin(F)
    colors=tw.greedy_colors(F)
    k=4*tw.period_size(colors)*sum(map(abs,v.values()))+1
    Z=tw.biased_list(colors,k,v)
    assert 8*tw.error(F,Z)<k
    print(f'Uniform construction: {tests} size pairs passed, including every relevant parity block.')
    print(f'Seven-clause example: {k} entries, worst clause fails {tw.error(F,Z)} times, budget K/8 = {k/8:g}.')



def long_minimal():
    # Replace (a,b,c) by three clauses whose projection is exactly a OR b OR c.
    F = F8.copy()
    X = [{**x} for x in X8]
    assert all(tw.fails(c,x) for c,x in zip(F,X))
    count=0
    for step in range(1,11):
        a,b,c = F.pop()
        special = X.pop()
        y,z = 2*step+2,2*step+3
        F.extend([(a,b,y),(-y,c,z),(-y,c,-z)])
        for x in X:
            x[y] = tw.literal(x,c)
            x[z] = 0
        X.extend([{**special,y:s,z:t} for s,t in [(0,0),(1,0),(1,1)]])
        for i,x in enumerate(X):
            assert [j for j,cl in enumerate(F) if tw.fails(cl,x)]==[i]
        k=5*len(F)-1
        assert k%2 == 1
        rr,idx,v=tw.signed_system(F,k)
        Z=tw.cycle(X,k)
        assert tw.width(F,Z)==1
        _,A=tw.compile_transfer(rr,5*len(F),tw.signed_targets(F,idx,v,Z))
        assert max(map(len,A))==1 and 8*tw.error(F,Z)<k
        count+=1
    print(f'Minimally unsatisfiable examples: {count} lengths with width one and fewer than K/8 misses per clause.')



def potential_checks():
    from itertools import combinations
    from math import comb
    count=0
    for n in (3,4,5):
        F=[tuple(s*j for s,j in zip(signs,triple))
           for triple in combinations(range(1,n+1),3)
           for signs in product((1,-1),repeat=3)]
        for k in (3,11,23):
            Z=tw.wildcard_list(F,k)
            L=2*k
            w=max(tw.width(F,Z),max(sum(x[j]=='*' for x in Z) for j in range(1,n+1)))
            for x in Z:
                assert sum(tw.fails(c,x) for c in F)==comb(n-sum(v=='*' for v in x.values()),3)
            assert max(0,(L-w)*n-2*L)**3 <= 40*w*L*L*n**3
            rows,_,s,_=build(F,k)
            _,A=tw.compile_transfer(rows,s,tw.original_targets(F,k,Z))
            assert max(map(len,A))==w
            count+=1
    print(f'Unpromised wildcard construction: {count} all-triples systems passed with exact rational potentials.')


if __name__=='__main__':
    assert __debug__
    check_rows()
    check_transfers()
    raw_tight()
    check_wild()
    joint()
    bias_checks()
    long_minimal()
    potential_checks()
    print('All checks passed. These finite checks do not prove asymptotic statements.')
