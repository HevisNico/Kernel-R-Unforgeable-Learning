"""Exact bounds with prescribed primary centers and a free choice of other centers."""
from brisbane import graph, check
from pathlib import Path
import argparse
from itertools import product, combinations
from collections import defaultdict
from functools import lru_cache

def labelling(data, holes):
    adj,balls,primary,mid,near=data
    single={v:int(v not in holes) for v in primary}
    routes=[(8,10,12,30),(118,116,114,96)]
    relays={v:(path[j-1] if j else None, path[j+1] if j<3 else None)
            for path in routes for j,v in enumerate(path)}
    ports={tuple(sorted((v,w))) for path in routes for v,w in zip(path,path[1:])}
    def edge(v,w):return tuple(sorted((v,w)))
    @lru_cache(None)
    def colors(pair):
        a,b=pair
        out=[]
        for t in (0,1):
            # residual = min(2, s_i - t)
            for x,y in product(range(single[a],3),range(single[b],3)):
                if x+y+t<3:continue
                if x==0 and not t or y==0 and not t:continue
                if (a in (12,114) and x+t<min(2+t,3)) or (b in (12,114) and y+t<min(2+t,3)):continue
                # A flag identifies an endpoint required to have no exposed neighbor.
                flags=(a,b) if t and x==y==1 and single[a] and single[b] and min(len(adj[a]),len(adj[b]))==2 else (None,)
                for tag in flags:
                    for relay in (0,1) if pair in ports else (0,):
                        out.append((t,{a:x,b:y},tag,relay))
        return out
    def transition(v):
        ns=sorted(near[v]);pairs=[edge(v,w) for w in ns]
        tables=[colors(e) for e in pairs]
        for color in product(*(range(len(tbl)) for tbl in tables)):
            entry=[t[j] for t,j in zip(tables,color)]
            b={w:it[0] for w,it in zip(ns,entry)}
            r={w:it[1][w] for w,it in zip(ns,entry)}
            for leaf in ((0,1) if v in (12,114) else (0,)):
                s=single[v]+sum(b.values())+leaf
                if not s or (v in (12,114) and s<3):continue
                if any(min(s-t,2)!=q[v] for t,q,tag,y in entry):continue
                if s+sum(single[w] for w in ns)<(4 if v in (12,114) else 2):continue
                charge=1+3*(v in (12,114))+sum((1<<max(0,2-z))-1 for z in r.values())
                if charge>=(1<<s):continue
                if any(r[w]<2 and s+r[w]+sum(single[u] for u in ns if u!=w)<4 for w in ns):continue
                exposed=sum(not b[w] and r[w]==1 and single[w] for w in ns)
                if exposed and any(tag==v for t,q,tag,y in entry):continue
                if v in relays:
                    prev,nxt=relays[v]
                    bits={w:y for w,(_,_,_,y) in zip(ns,entry)}
                    if prev is None:
                        if bits[nxt]!=int(sum(b.values())==b[nxt]):continue
                    elif nxt is None:
                        if bits[prev] and exposed>=2:continue
                    else:
                        flag=bits[prev]
                        if v in (10,116) and single[v] and b[prev]:flag=0
                        if v in (12,114):flag=int(flag and b[prev] and b[nxt] and not leaf)
                        if bits[nxt]!=flag:continue
                yield dict(zip(pairs,color)), sum(b.values())+2*leaf

    table={():0}
    front=[]
    peak=0
    for v in sorted(primary):
        incoming=[e for e in front if v in e]
        outgoing=sorted(edge(v,w) for w in near[v] if w>v)
        rest=[e for e in front if v not in e]
        idx=[front.index(e) for e in incoming]
        keep=[front.index(e) for e in rest]
        T=defaultdict(list)
        for choice,cost in transition(v):
            T[tuple(choice[e] for e in incoming)].append((tuple(choice[e] for e in outgoing),cost))
        new={}
        for state,value in table.items():
            pre=tuple(state[j] for j in idx)
            sub=tuple(state[j] for j in keep)
            for suffix,cost in T[pre]:
                z=sub+suffix
                if value+cost<new.get(z,1000):new[z]=value+cost
        front=rest+outgoing;table=new
        peak=max(peak,len(table))

    return table[()],peak

def corner(balls, reverse, extra):
    """Prove the two local exclusions by enumerating syndrome planes.

    Allow centers from an upper envelope. Only commutators whose entire
    possible overlap is inside the tested patch have to vanish here.
    """
    def site(i):
        # The two patches have mirrored incidences but not consecutive labels.
        mirror = {7:119, 8:118, 9:117, 10:116, 11:115, 12:114, 13:113,
                  16:110, 17:109, 28:98, 29:97, 30:96, 31:95, 32:94}
        return mirror[i] if reverse else i
    patch = {site(i) for i in (9,10,11,12,13,17,29,30,31)}
    centers = [site(i) for i in (8,extra,11,12,17,28,30,32)]
    avoid = {1 << centers.index(site(i)) for i in (28,32)}
    pairs = [(i,j) for i,j in combinations(range(len(centers)),2)
             if balls[centers[i]] & balls[centers[j]] <= patch]
    domains = {}
    for q in patch:
        mask = sum(1 << i for i,v in enumerate(centers) if v in balls[q])
        eligible = [r for r in range(1,1 << len(centers)) if not r & ~mask]
        options = []
        for x,z in combinations(eligible,2):
            plane = {x,z,x ^ z}
            if x ^ z <= z or plane & avoid:
                continue
            parity = sum(1 << p for p,(i,j) in enumerate(pairs)
                         if ((x >> i & 1)*(z >> j & 1)) ^ ((x >> j & 1)*(z >> i & 1)))
            options.append((plane,parity))
        domains[q] = options
    order = [site(i) for i in (29,31,9,10,11,13,30,12,17)]
    masks = []
    for k in range(len(order)):
        seen = set(order[:k+1])
        masks.append(sum(1 << p for p,(i,j) in enumerate(pairs)
                         if balls[centers[i]] & balls[centers[j]] <= seen))
    def solve(k,used,parity):
        if k == len(order):
            return True
        for plane,y in domains[order[k]]:
            if not ((parity ^ y) & masks[k]) and plane.isdisjoint(used):
                if solve(k+1,used | plane,parity ^ y):
                    return True
        return False
    check(not solve(0,set(),0),'allowed corner')


def main(folder):
    data = graph(folder)
    adj,balls,primary,mid,near = data
    check(10 in primary and 116 in primary, 'primary holes')
    check(adj[13] == {12} and adj[113] == {114}, 'pendant sites')
    for reverse in (False,True):
        for extra in (9,10):
            corner(balls,reverse,extra)
    print('All four local exclusions verified.')
    import csv
    with (folder/'brisbane51.csv').open(encoding='ascii') as f:
        centers = [int(a) for a,b in list(csv.reader(f))[1:]]
    check(len(set(centers)) == len(centers) == 76 and
          primary-set(centers) == {10,116}, 'anchor witness')
    for holes,expected in [({10,116},48),({10},46),({116},46),(set(),46)]:
        cost,peak = labelling(data,holes)
        check(cost == expected, 'sweep minimum')
        print('Omitted primaries',sorted(holes),'minimum doubled cost',cost,
              'peak',peak,'rank at least',len(primary)-len(holes)+cost//2)
    print('Optimum under the primary-center requirement: 51.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', required=True, type=Path)
    main(parser.parse_args().check)
