"""Reproduce all discrete checks. No external randomness or third-party packages."""
import csv
import hashlib
import runpy
import sys
from pathlib import Path
from collections import Counter, defaultdict
from itertools import product
from network import Circuit

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root.parent))
from interval import ordered, observe, select_pairs

if not __debug__:
    raise RuntimeError('Assertions required')
ref = None
if len(sys.argv)>1:
    path = Path(sys.argv[1]).resolve()
    expected = "0e4ec0aad75f4be5ab9930421ca4577fc947147023b8b37ad5a295209b6629bb"
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError("the supplied file differs from the pinned closure.py")
    ref = runpy.run_path(str(path))['step']
direct, crossed = [Circuit(c,ref) for c in (False,True)]


def side(pair):
    a,b = pair
    return None if a==b else int(a>b)  # F < s, 0 if left fired first at the split

def counts(pair):
    return tuple((x=='F')+(y=='F') for x,y in zip(*pair))

def level(pair):
    a,b=pair
    return a.count('s')==b.count('s')==5 and a[-1]==b[-1]=='F'

def check(net,pairs):
    bits = [side(p) for p in pairs]
    if net.crossed:
        bits = [a if a!=b and b is not None else None for a,b in zip(bits[::2],bits[1::2])]
    value = None if None in bits else sum(bits)%2
    public,first,second,before,after = net.run(pairs)
    assert first[-1]=={None:(0,0),0:(1,0),1:(0,1)}[value]
    assert all(o[-1] in ((0,0),(1,1)) for o in public)
    if value is not None:
        assert all(after)
        assert first[:3]==((1,25,6) if net.crossed else (1,13,3))
    # Only the actual first release goes to the scheduler.
    release = {(1,0):0, (0,1):1, (0,0):None}[first[-1]]
    return release,(public,first[:-1],second,after)

def local():
    # The first six cells form a closed subsystem. Check all 3 x 4 transitions.
    local_flags = {None:(1,0,0,1,0,0),0:(1,1,1,1,1,0),1:(1,1,0,1,1,1)}
    off = direct.memory[0]
    start = direct.start()
    assert start[:off] == (1,)*off and start[off:off+6]==local_flags[None]
    for old,flags in local_flags.items():
        state = start[:off]+flags+start[off+6:]
        for x,y in product((0,1), repeat=2):
            lines = {p for p,v in zip(direct.labels[0],(x,y)) if v}
            new,_ = direct.send(state,lines)
            expected = old if old is not None or x==y else y
            assert new[:off+6]==(1,)*off+local_flags[expected]
    print('Local latch: all 12 transitions checked')

def exhaustive(net):
    # Each non-tie includes FF before and after the first split and a reversal.
    example=[('sFFsF','sFsFF'),('sFsFF','sFFsF'),('sFFFF','sFFFF')]
    seen,outputs=defaultdict(set),Counter()
    for idx in product(range(3),repeat=len(net.labels)):
        pairs=[example[i] for i in idx]
        k,view=check(net,pairs)
        outputs[k]+=1
        match = tuple({x,y}=={0,1} for x,y in zip(idx[::2],idx[1::2])) if net.crossed else ()
        seen[tuple(map(counts,pairs)),match].add(view)
    assert all(len(s)==1 for s in seen.values())
    assert outputs==({0:4,1:4,None:721} if net.crossed else {0:4,1:4,None:19})
    print(len(net.cells),'cells,',net.n,'ports, all outcome vectors',dict(outputs))

def original():
    c=Counter()
    for line in (root/'race40.txt').read_text().splitlines():
        name,story,a,b,ra,rb=line.split()
        if story=='incomplete':
            c['excluded']+=1
            continue
        def l2(r):
            return r.split(',')[1]
        pred={('0','0'):'tie',('0','1'):'A_wins_late_loser',
              ('1','0'):'B_wins_late_loser'}[l2(ra),l2(rb)]
        assert story==pred
        c[story]+=1
    print('Original R, target histories recovered by two L2 flags',dict(c))
    assert sum(c.values())==40 and c['excluded']==2

def crossed_pairs(pairs):
    pending={}
    for p in pairs:
        if side(p) is None:
            continue
        v=counts(p)
        if v in pending:
            yield pending.pop(v),p
        else:
            pending[v]=p

def triples(pairs):
    for i in range(0,len(pairs)-2,3):
        yield pairs[i:i+3]

def readers(name, bits):
    bits = tuple(bits)
    events = tuple(ordered(bits))
    a,view = observe(events,len(bits),diagnostics=True)
    b,_ = observe(events,len(bits))
    opposite = tuple(1-x for x in bits)
    c,other = observe(ordered(opposite),len(bits),diagnostics=True)
    assert a==b==bits and c==opposite and view==other
    print(name, len(bits), "order bits, both readers agree, same view after reversal")


def replay():
    with (root/'t4.tsv').open() as f:
        rows=list(csv.DictReader(f,delimiter='\t'))
    assert [r['id'] for r in rows]==[f'{arm}_r{i:03}' for arm,n in [('t4s1',180),('t4s3',90)] for i in range(1,n+1)]
    words=[r['word'] for r in rows]
    assert all(len(w)==24 and w[:4]=='ssss' and set(w[4:])<={'s','F'} for w in words)
    totals=Counter()
    raw, repeated = [], []
    for arm,w in [('S1',words[:180]),('S3',words[180:])]:
        entering=[x for x in w if x[4]=='F']
        assert (len(entering),sum('s' not in x[5:] for x in entering))==((104,22) if arm=='S1' else (45,9))
        pairs=list(zip(w[::2],w[1::2]))
        split=[p for p in pairs if side(p)!=None]
        equal=[p for p in split if level(p)]
        print(arm,'pairs, split, same five writes and final F, left F among these:',
              len(pairs),len(split),len(equal),sum(side(p)==0 for p in equal))
        totals.update(pairs=len(pairs),split=len(split),equal=len(equal))
        for mode,group in [('fixed',pairs),('split',split),('equal',equal)]:
            hist=Counter()
            for group3 in triples(group):
                k,view=check(direct,group3)
                hist[k]+=1
                if mode=='fixed':
                    if k is not None:
                        raw.append(k)
                    totals['accepted']+=int(k is not None)
                    totals['accepted_equal']+=int(k is not None and all(map(level,group3)))
                    for i in range(3):
                        swapped=group3.copy()
                        swapped[i]=swapped[i][::-1]
                        flip,alt=check(direct,swapped)
                        assert alt==view and flip==(None if k is None else 1-k)
            print(' ',mode,'triples',dict(hist),'leftover pairs',len(group)%3)
        cp=list(crossed_pairs(pairs))
        valid=[(p,q) for p,q in cp if side(p)!=side(q)]
        totals.update(matched=len(cp),opposite=len(valid))
        # Fixed blocks of 3 matched repeats, including rejects.
        hist=Counter()
        for block in triples(cp):
            seq=[p for pair in block for p in pair]
            k,view=check(crossed,seq)
            mask, kept = select_pairs(tuple(map(side,seq)))
            assert k == (sum(kept)%2 if all(mask) else None)
            if k is not None:
                repeated.append(k)
            hist[k]+=1
            for i in (0,2,4):
                t=seq.copy()
                t[i:i+2]=t[i:i+2][::-1]
                flip,alt=check(crossed,t)
                assert alt==view and flip==(None if k is None else 1-k)
        print('  matched repeats, opposite, fixed crossed blocks, leftover repeats:',
              len(cp),len(valid),dict(hist),len(cp)%3)
        # Separate post-selection illustration, not an online yield estimate.
        for block in triples(valid):
            k,_=check(crossed,[p for pair in block for p in pair])
            assert k is not None
            totals['postselected_crossed']+=1
    assert (len(raw),len(repeated)) == (19,2)
    readers('Direct',raw)
    readers('Crossed',repeated)
    print('Totals',dict(totals))
    assert (totals['pairs'],totals['split'],totals['equal'],totals['accepted'],totals['accepted_equal'])==(135,96,68,19,8)
    for subset in ('split','equal'):
        selected=[(a,b) for a,b in zip(rows[:100:2],rows[1:100:2]) if a['word']!=b['word']
                  and (subset=='split' or level((a['word'],b['word'])))]
        for field in ('vq_min_3','vmem1_23','fire_latency_23'):
            r=Counter('tie' if a[field]==b[field] else 'right' if
                      (a[field]<b[field])==(a['word']<b['word']) else 'wrong' for a,b in selected)
            print('  lower predicts F side',subset,field,dict(r))
    print('Public example S1 001/002',words[:2],counts(words[:2]),'F side',side(words[:2]))

def biased():
    # Arbitrary, asymmetric, correlated lane law. Integer weights per labelled pair.
    w={'FF':7,'Fs':9,'sF':1,'ss':13}
    same=Counter()
    drift=Counter()
    for p,q in product(w,repeat=2):
        if p==q or set(p)!={'F','s'}:
            continue
        if sorted(p)!=sorted(q):
            continue
        same[side(p)]+=w[p]*w[q]
        drift[side(p)]+=w[p]*w[q[::-1]]
    assert same=={0:9,1:9} and drift=={0:81,1:1}
    print('Crossed acceptance weights under repeat symmetry',dict(same),'and reversed drift',dict(drift))

if __name__=='__main__':
    original()
    local()
    for circuit in (direct,crossed):
        exhaustive(circuit)
    replay()
    biased()
    print('Transitions',direct.calls+crossed.calls,'reference compared',ref is not None)
