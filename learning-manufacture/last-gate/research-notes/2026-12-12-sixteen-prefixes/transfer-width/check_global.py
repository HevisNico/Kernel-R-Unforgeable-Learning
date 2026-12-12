"""Finite tests for the accompanying paper. Run with Python 3.10+ and assertions."""
import json
import random
from collections import Counter
from itertools import combinations
from pathlib import Path
import anchored as er
import parity_repair as old
import global_checks as gc
import damage_lists as dl
import prism


def latin(q):
    return [(1+i,1+q+j,1+2*q+(i^j)) for i in range(q) for j in range(q)]


def four(q):
    for i in range(q):
        for j in range(q):
            for h in range(1,q):
                a,b=i^h,j^h
                if i<a and j<b:
                    yield (1<<(i*q+j))|(1<<(i*q+b))|(1<<(a*q+j))|(1<<(a*q+b))


def check_latin():
    for q in (2,4,8,16,32):
        F=latin(q)
        checks=gc.System()
        rank=gc.System()
        for m in four(q):
            checks.add(m,0)
        for c in F:
            rank.add(gc.row(c)[0],0)
        assert rank.checkpoint()==3*q-(q.bit_length()-1)-2
        assert rank.checkpoint()+checks.checkpoint()==q*q
        if q<=8:
            blocks,count=gc.relation_blocks(F)
            assert len(blocks)==1 and count['min_votes']==count['max_votes']==q-1
        if q<=4:
            labels=set()
            for word in range(1<<(3*q)):
                labels.add(sum(((gc.row(c)[0]&word).bit_count()%2)<<j for j,c in enumerate(F)))
            check_set={x for x in range(1<<(q*q)) if all((x&m).bit_count()%2==0 for m in four(q))}
            assert check_set==labels
        print(f'Latin block q={q}: affine rank {rank.checkpoint()}, independent four-row tests {checks.checkpoint()}.')
    print('All 65,552 binary labelings at q=2 and q=4 classified correctly.')


def check_prisms():
    for q,length,den in ((2,10,2),(4,12,4),(8,24,8)):
        F,planted,wrong=prism.family(q,length,den)
        assert not dl.missed(F,planted)
        assert wrong=={j for j,c in enumerate(F)
                       if (planted&gc.row(c)[0]).bit_count()%2!=gc.row(c)[1]}
        counts=Counter(abs(l) for c in F for l in c)
        errors=Counter(abs(l) for j in wrong for l in F[j])
        assert all(errors[x]*den<=counts[x] for x in counts)
        blocks,stat=gc.relation_blocks(F)
        assert stat['bad']==0 and stat['min_votes']==stat['max_votes']==q-1
        assert all(len(B)==q*q for B in blocks)
        summary=gc.rank_summary(F,blocks)
        assert summary['local_ok'] and not summary['global_ok'] and summary['defect']==1
        before=old.observed(F)
        labels,votes=old.majority(before)
        assert before==labels and all(n==q-1 and s in (0,n) for n,s in votes.values())
        assert old.affine(labels,list(counts)) is None
        word,t=gc.one_release(F,blocks)
        assert word is not None and not dl.missed(F,word)
        print(f'Prism q={q}, L={length}: {len(counts)} variables, {len(F)} clauses, '
              f'{len(blocks)} blocks, {stat["checks"]} unanimous checks, {q*q} wrong labels for planted word, '
              f'maximum local error 1/{den}, ranks {summary["local_rank"]}/{summary["global_rank"]}. Verified SAT witness.')
        if q==2:
            for mask in range(1,1<<len(blocks)):
                selected=[B for i,B in enumerate(blocks) if (1<<i)&mask]
                deficit=gc.rank_summary(F,selected)['defect']
                assert deficit*length<=len(selected)
            rng=random.Random(63)
            for _ in range(128):
                weights=[rng.randrange(1,1000) for c in F]
                x,rejected=gc.weighted(F,blocks,weights)
                assert length*sum(weights[i] for j in rejected for i in blocks[j])<=sum(weights)
                assert length*sum(weights[i] for i in dl.missed(F,x))<=sum(weights)
            print(f'Checked all {(1<<len(blocks))-1} nonempty block sets and 128 weight vectors at L={length}.')
            for r in (1,3):
                plan=gc.produce(F,201,r,exact=False,compare=False)
                assert len(plan["words"])==201
                for j,c in enumerate(F):
                    total=sum(not any(dl.literal(l,x) for l in c) for x in plan['words'])
                    assert total==sum(plan['loads'][j])
                print(f'Rank-only response at K=201, r={r}: maximum load {plan["w"]}.')


def check_detect():
    # A small arbitrary linear system including a possible six-point complete pairing.
    rng=random.Random(204)
    number=0
    for _ in range(120):
        vertices=list(range(1,11))
        options=list(combinations(vertices,3))
        rng.shuffle(options)
        used=set()
        F=[]
        for c in options:
            pairs=set(combinations(c,2))
            if not (used & pairs):
                used.update(pairs)
                F.append(tuple(v*rng.choice((-1,1)) for v in c))
        if {abs(l) for c in F for l in c}!=set(vertices):
            continue
        blocks,stat=gc.relation_blocks(F)
        independent=gc.Partition(len(F))
        count=wrong=0
        for C in combinations(range(len(F)),4):
            a=b=0
            for j in C:
                m,r=gc.row(F[j])
                a^=m
                b^=r
            if a==0:
                count+=1
                wrong+=b
                for j in C:
                    independent.union(j,C[0])
        assert (count,wrong)==(stat['checks'],stat['bad'])
        assert all(len({independent.root(j) for j in B})==1 for B in blocks)
        assert len({independent.root(j) for j in range(len(F))})==len(blocks)
        answer,_=gc.one_release(F,blocks)
        assert answer is None or not dl.missed(F,answer)
        number+=1
    print(f'Four-row partitions, violations and returned witnesses checked by enumeration on {number} systems.')


def check_tables():
    data=json.loads(Path(__file__).with_name('example.json').read_text())
    F,k=data['formula'],data['k']
    base=dl.signed_transfer(F,k)
    assert base[-1]['w']==12
    inst,(width,r,table,A)=gc.combined(F,k)
    assert width==0
    for i in range(k):
        x=er.probe(inst,i)
        assert er.bad(inst['rows'],x)=={inst['s']+i}
        y=er.evaluate(inst,table,x)
        assert y[inst['m']]==1 and not er.bad(inst['rows'],y)
    print(f'Nine-variable example: signed baseline 12, combined width {width}, chosen list r={r}. All {k} probes verified.')
    F,_,_=prism.family(q=2,length=10,density=2)
    inst,(width,r,table,A)=gc.combined(F,17,compare=False)
    assert width==0 and all(not er.bad(inst['rows'],w) for w in table)
    print('Small prism: verified all 17 compiled outputs at width zero.')


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_latin()
    check_detect()
    check_prisms()
    check_tables()
    print('All checks passed. These tests do not implement the PCP reduction.')
