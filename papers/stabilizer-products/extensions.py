"""Construct and verify a linked five-cell example with parameters [[635,51,9]]."""
import argparse
import csv
from itertools import combinations
from pathlib import Path
from brisbane import graph, lower, check, reduce_row, bits


def symp(p,q,n):
    return (((p >> n) & q) ^ (p & (q >> n))).bit_count() & 1


def word(string,n):
    return sum(1 << (i+j*n) for i,t in enumerate(string)
               for j,axis in enumerate(('XY','ZY')) if t in axis)


def basis(rows):
    out = {}
    for p in rows:
        t = reduce_row(p,out)
        if t:
            out[t.bit_length()-1] = t
    return out


def centralizer(rows,n):
    # Equations in the unknown X and Z components, in that order.
    dual = basis([(p >> n) | ((p & ((1 << n)-1)) << n) for p in rows])
    for i in range(2*n):
        if i not in dual:
            v = 1 << i
            for j in sorted(dual):
                if (dual[j] & v).bit_count() & 1:
                    v |= 1 << j
            yield v


def frame(rows,first,n):
    # Symplectic elimination with the prescribed first logical X.
    todo = [first]+list(centralizer(rows,n))
    pairs = []
    while todo:
        a = todo.pop(0)
        b = next((t for t in todo if symp(a,t,n)),0)
        if not b:
            continue
        pairs.append((a,b))
        todo = [t ^ (a*symp(b,t,n)) ^ (b*symp(a,t,n)) for t in todo]
    check(pairs[0][0] == first and len(pairs) == 51,'logical frame')
    vectors = [p for pair in pairs for p in pair]
    for j,p in enumerate(vectors):
        check(all(not symp(p,t,n) for t in rows),'logical centralizer')
        check(all(symp(p,t,n) == int((j ^ 1) == i)
                  for i,t in enumerate(vectors)), 'canonical pairs')
    check(len(basis(rows+vectors)) == 178, 'logical independence')
    return pairs


def example(folder):
    cell = graph(folder)
    lower(folder,cell,51)
    adj = cell[0]
    def distance(ns,u):
        d = {u:0}
        queue = [u]
        for v in queue:
            for w in ns[v]:
                if w not in d:
                    queue.append(w)
                    d[w] = d[v]+1
        check(len(d)==len(ns),'connected')
        return d
    diameter = max(max(distance(adj,v).values()) for v in range(127))
    check(diameter == 26 and all(len(adj[v])==2 for v in (0,6,126))
          and all(distance(adj,v)[w]>=3 for v,w in combinations((0,6,126),2)),
          'diameter or ports')
    rows = []
    with (folder/'brisbane51.csv').open(encoding='ascii') as f:
        for i,s in list(csv.reader(f))[1:]:
            rows.append((int(i),word(s,127)))
    first = word('ZYZ',127)
    pairs = frame([p for i,p in rows],first,127)
    ns = [{127*c+w for w in adj[v]} for c in range(5) for v in range(127)]
    for c,a in enumerate((48,51,67,70),1):
        b = c*127+63
        ns[a].add(b)
        ns[b].add(a)
    check(max(map(len,ns))==3,'maximum degree')
    def insert(p,c):
        return ((p & ((1 << 127)-1)) | ((p >> 127) << 635)) << (127*c)
    generators = [(127*c+i,insert(p,c)) for c in range(5) for i,p in rows]

    # The outer code and an anticommuting logical pair.
    stabilizers = ['XZZXI','IXZZX','XIXZZ','ZXIXZ']
    outer = [word(t,5) for t in stabilizers]
    check(len(basis(outer)) == 4 and all(not symp(p,q,5)
          for p,q in combinations(outer,2)), 'outer generators')
    syndromes = {tuple(symp(word('I'*i+letter,5),t,5) for t in outer)
                 for letter in 'XYZ' for i in range(5)}
    check(len(syndromes)==15 and (0,0,0,0) not in syndromes, 'outer distance')
    def lift(s,j):
        x,z = pairs[j]
        p = 0
        for c,t in enumerate(s):
            # The first-channel Y on cells one and two goes to the light logical.
            a = x ^ z if j==0 and c in (1,2) else x
            p ^= insert((a*int(t in 'XY')) ^ (z*int(t in 'YZ')),c)
        return p
    for j in range(51):
        for t in stabilizers:
            generators.append((55,lift(t,j)))
    rows = [p for _,p in generators]
    check(len(basis(rows))==len(rows)==584,'rank on linked graph')
    check(all(not symp(p,q,635) for p,q in combinations(rows,2)), 'commutation')
    a,b = lift('IYYIX',0),lift('ZZZZZ',0)
    check(symp(a,b,635) and all(not symp(p,t,635) for p in rows
          for t in (a,b)), 'logical pair')
    def support(p):
        return list(bits((p | (p >> 635)) & ((1 << 635)-1)))
    check(len(support(a))==9,'logical weight')
    radii = {u:distance(ns,u) for u in set(a for a,_ in generators)}
    radius = max(max(radii[u][i] for i in support(p)) for u,p in generators)
    check(radius <= 18,'check radius')
    print(f'[[635,51,9]]: 584 independent commuting generators. Listed radius {radius}.')
    print('Weight-nine logical support',support(a))
    return generators


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', required=True, type=Path)
    example(parser.parse_args().check)
