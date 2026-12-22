#!/usr/bin/env python3
"""Finite checks for What survives every continuation? Python 3.10+.
All stored transition tables are regenerated. No imports beyond the standard library.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product, combinations


def check(ok, name):
    if not ok:
        raise AssertionError(name)


def forward(x, path, table):
    for w in path:
        x = table[x][w]
    return x


def closure(graph, s):
    todo = [s]
    reached = {s}
    while todo:
        for y in graph[todo.pop()]:
            if y not in reached:
                todo.append(y)
                reached.add(y)
    return reached


def inspect(fib, table, h, r):
    # States are pairs (visible vertex, private tag).
    uni = set(table)
    rev = {s: set() for s in uni}
    graph = {}
    check(uni == set().union(*fib.values()), 'total domain')
    for s, row in table.items():
        check(set(row) == set(table[next(iter(fib[s[0]]))]), 'common menu')
        graph[s] = set(row.values())
        check(len(row) == len(graph[s]) >= 2, 'distinct alternatives')
        for v, t in row.items():
            check(t in fib[v], 'destination')
            rev[t].add(s)
    root = next(iter(uni))
    check(closure(graph, root) == closure(rev, root) == uni, 'strong connectivity')
    # Exact reachability at each of the forbidden distances.
    for s in uni:
        frontier = {s}
        for _ in range(h):
            frontier = {x for z in frontier for x in graph[z]}
            check(s not in frontier, 'short return')
    # Full subset search from each visible vertex, including all path lengths.
    todo = [frozenset(f) for f in fib.values()]
    sets = set(todo)
    while todo:
        f = todo.pop()
        for v in table[next(iter(f))]:
            new = frozenset(table[x][v] for x in f)
            if new not in sets:
                todo.append(new)
                sets.add(new)
    check(min(map(len, sets)) == r, 'minimum rank')
    check(all(any(f <= cell and len(f) == r for f in sets)
              for cell in fib.values()), 'minimum images')
    return len(sets)


def suffix(q, ell, h, r):
    # Detect short cycles by actual shift paths, not by using the period formula.
    words = list(product(range(q), repeat=ell))
    special = {}
    for d in range(1, h+1):
        for block in product(range(q), repeat=d):
            steps = (block*((ell+d-1)//d+1))[:ell+d]
            w = steps[:ell]
            if w not in special:
                orbit = [steps[i:i+ell] for i in range(d)]
                for i, z in enumerate(orbit):
                    check(z not in special, 'overlapping cycles')
                    special[z] = (d, orbit[(i+1) % d], z == min(orbit))
    size = {w: r*(1+h//(r*special[w][0])) if w in special else r for w in words}
    fib = {w: {(w,i) for i in range(m)} for w,m in size.items()}
    tab = {s: {} for f in fib.values() for s in f}
    zero = (0,)*ell
    def fill(extra):
        for w, i in tab:
            for a in range(q):
                v = w[1:]+(a,)
                if w in special and special[w][1] == v:
                    j = (i+special[w][2]) % size[v]
                else:
                    j = (i+extra*(w == zero and a == 1)) % r
                tab[(w,i)][v] = (v,j)
    def write(x, letters):
        for a in letters:
            x = tab[x][x[0][1:]+(a,)]
        return x
    fill(0)
    excursion = (1,)+zero
    delta = (ell+2-write((zero,0), excursion)[1]) % r
    fill(delta)
    base = (0,)*(ell+1)
    for x in sorted(fib[zero]):
        ends = {write(x, excursion*j+base*(r-1-j))[1] % r for j in range(r)}
        check(ends == set(range(r)), 'writing, common start and time')
    return fib, tab


def suffix_tests():
    cases = states = subsets = 0
    for q, limit in ((2,7),(3,5),(4,4)):
        for ell in range(1,limit+1):
            for h in range(1,ell+1):
                if ell < 2*h-2:
                    continue
                for r in range(1,5):
                    fib, table = suffix(q,ell,h,r)
                    n = r*(q**ell+sum(q**d for d in range(1,h//r+1)))
                    check(n == len(table), 'window cost')
                    subsets += inspect(fib,table,h,r)
                    states += n
                    cases += 1
    print(f'Window machines: {cases}, states: {states}, reachable subsets: {subsets}')


def complete(n, r):
    vertices = range(n)
    if r == 2:
        fib = {v: {(v,(bit,t)) for bit in (0,1) for t in (0,1)
                   if (v>0 or t == 0) and (v<n-1 or t == 1)} for v in vertices}
    else:
        fib = {v: {(v,i) for i in range(r)} for v in vertices}
    tab = {}
    for f in fib.values():
        for v,i in f:
            row = {}
            for w in vertices:
                if v == w:
                    continue
                if r == 2:
                    b,t = i
                    k = (b ^ int(t and v>w), int(w>v))
                else:
                    k = (i+int(v>w)) % r
                row[w] = (w,k)
            tab[(v,i)] = row
    return fib,tab


def complete_tests():
    cases = states = subsets = 0
    for n,r in product(range(3,13),range(2,8)):
        fib,tab = complete(n,r)
        check(len(tab) == (4*n-4 if r == 2 else r*n),'complete cost')
        subsets += inspect(fib,tab,3,r)
        states += len(tab)
        cases += 1
        root = min(fib[0])
        if r == 2:
            endings = {forward(root, p, tab) for p in [(1,0)*3, (1,2,0)*2]}
        else:
            endings = {forward(root, (1,2,0)*(r-1-j)+(2,1,0)*j, tab)
                       for j in range(r)}
        check(endings == fib[0], 'complete writing')
    print(f'Complete graphs: {cases}, states: {states}, reachable subsets: {subsets}')


def exhaustive_triangle():
    # Up to relabeling visible vertices, these are all allocations below eight
    # states with at least two states above each vertex. Maps are fully labeled.
    for sizes in ((2,2,2),(2,2,3)):
        edges = list(permutations(range(3),2))
        options = [list(product(range(sizes[v]),repeat=sizes[u])) for u,v in edges]
        count = passed = 0
        for maps in product(*options):
            count += 1
            arc = dict(zip(edges,maps))
            # Directly enumerate the closed walks of length two and three.
            def fixed(p):
                for x in range(sizes[p[0]]):
                    z = x
                    for a,b in zip(p,p[1:]+p[:1]):
                        z = arc[a,b][z]
                    if z == x:
                        return True
                return False
            if any(fixed(c) for c in ((0,1),(0,2),(1,2),(0,1,2),(0,2,1))):
                continue
            # Can some walk reduce its starting fiber to a singleton?
            pairs = {(v,x,y) for v,k in enumerate(sizes) for x,y in combinations(range(k),2)}
            while True:
                keep = {(v,x,y) for v,x,y in pairs if all(
                    (w,*sorted((arc[v,w][x],arc[v,w][y]))) in pairs
                    for w in range(3) if v != w)}
                if keep == pairs:
                    break
                pairs = keep
            # A persistent pair excludes rank one. A fiber has size two.
            passed += bool(pairs)
        check(passed == 0,'smaller triangle')
        print(f'Triangle {sizes}: {count} tables, {passed} feasible at rank two')


def stationary(fib,tab,r,tag):
    # Test the stationary conditional law under nonuniform visible transitions.
    modes = sorted(tab)
    pos = {x:i for i,x in enumerate(modes)}
    n = len(modes)
    mat = [[F(int(i==j)) for j in range(n)]+[F(0)] for i in range(n)]
    for x in modes:
        for k,v in enumerate(sorted(tab[x])):
            d = len(tab[x])
            mat[pos[tab[x][v]]][pos[x]] -= F(2*(k+1),d*(d+1))
    mat[-1] = [F(1)]*(n+1)
    for i in range(n):
        k = next(k for k in range(i,n) if mat[k][i])
        mat[i],mat[k] = mat[k],mat[i]
        p = mat[i][i]
        mat[i] = [x/p for x in mat[i]]
        for k in range(n):
            if k != i and mat[k][i]:
                p = mat[k][i]
                mat[k] = [a-p*b for a,b in zip(mat[k],mat[i])]
    pi = {x:mat[pos[x]][-1] for x in modes}
    check(min(pi.values())>0 and sum(pi.values()) == 1, 'positive law')
    for f in fib.values():
        mass = sum(pi[x] for x in f)
        for i in range(r):
            check(sum(pi[x] for x in f if tag(x)==i)*r == mass, 'conditional classes')
    count = 0
    for f in fib.values():
        start = tuple(sorted(f))
        seen = {start}
        todo = [start]
        while todo:
            image = todo.pop()
            if len(set(image)) == r:
                count += 1
                for y in set(image):
                    check(sum(pi[x] for x,z in zip(start,image) if z==y)*r ==
                          sum(pi[x] for x in start), 'conditional path law')
            for v in tab[image[0]]:
                new = tuple(tab[x][v] for x in image)
                if new not in seen:
                    todo.append(new)
                    seen.add(new)
    return count


def stationary_tests():
    count = 0
    for r in (1,2,3):
        fib,tab = suffix(2,2,2,r)
        count += stationary(fib,tab,r,lambda x:x[1]%r)
    for n,r in product((3,4,5),(2,3)):
        fib,tab = complete(n,r)
        count += stationary(fib,tab,r,lambda x:x[1][0] if r==2 else x[1])
    print(f'Stationary tests: 9 exact rational systems, {count} minimum-rank maps')


def four_states():
    states = range(4)
    rows = [list(permutations([y for y in states if y != x],2)) for x in states]
    counts = Counter()
    pairs = 0
    for table in product(*rows):
        for g in product((0,1), repeat=4):
            if not all(g[table[x][a]]==a for x,a in product(states,(0,1))):
                continue
            pairs += 1
            for x,u in product(states,(0,1)):
                v = 1-u
                if forward(x,(u,u),table) == forward(x,(v,u),table):
                    counts[2] += 1
                else:
                    check(forward(x,(v,v,u),table) in
                        [forward(x,(a,u,u),table) for a in (u,v)], 'collision')
                    counts[3] += 1
    check((pairs,counts[2],counts[3]) == (96,384,384), 'four-state census')
    print(f'Four modes: {pairs} labeled pairs, {counts[2]} two-step and {counts[3]} three-step witnesses')


def predictive_tests():
    # Exhaust all 96 labeled four-mode machines with every one of the
    # 16 assignments of probabilities 1/3 and 2/3 for the next symbol 1.
    # Also test intermediate divisors in larger examples.
    def classify(cells, rows, prob):
        def refine(lbl):
            keys = {}
            return {x: keys.setdefault((lbl[x],prob[x],tuple(lbl[z] for z in rows[x])),
                                       len(keys)) for x in rows}
        g = {x:i for i,cell in enumerate(cells) for x in cell}
        while True:
            new = refine(g)
            if len(set(new.values())) == len(set(g.values())):
                break
            g = new
        seen = {frozenset(c) for c in cells}
        todo = list(seen)
        while todo:
            c = todo.pop()
            for a in range(2):
                z = frozenset(rows[x][a] for x in c)
                if z not in seen:
                    todo.append(z)
                    seen.add(z)
        r = min(map(len,seen))
        minima = [c for c in seen if len(c)==r]
        sizes = {n for c in minima for n in Counter(g[x] for x in c).values()}
        check(len(sizes)==1, 'class sizes')
        k = sizes.pop()
        check(r%k == 0, 'class divisor')
        return r,k

    counts = Counter()
    options = [list(permutations([y for y in range(4) if y != x],2)) for x in range(4)]
    for table in product(*options):
        for g in product((0,1), repeat=4):
            if not all(g[table[x][a]]==a for x,a in product(range(4),(0,1))):
                continue
            cells = [{x for x in range(4) if g[x]==a} for a in range(2)]
            for prob in product((1,2),repeat=4):
                r,k = classify(cells,dict(enumerate(table)),prob)
                check((k==2) == (r==2 and all(len({prob[x] for x in f})==1 for f in cells)),
                      'binary dichotomy')
                counts[r,k] += 1
    print('Four-mode probability assignments (rank, multiplicity):',sorted(counts.items()))
    check(sum(counts.values())==1536,'four-mode laws')
    cases = 0
    for r in range(2,13):
        for d in range(1,r+1):
            if r%d: continue
            fib,tab = suffix(2,2,2,r)
            # Probability of the second symbol is (1 + tag mod d)/(1+d).
            prob = {x:F(1+x[1]%d,1+d) for x in tab}
            rows = {x:[tab[x][u] for u in sorted(tab[x])] for x in tab}
            check(classify(list(fib.values()),rows,prob)==(r,r//d),'predicted divisor')
            cases += 1
    print(f'Divisor constructions, ranks 2 through 12: {cases}')


if __name__ == '__main__':
    four_states()
    suffix_tests()
    complete_tests()
    exhaustive_triangle()
    stationary_tests()
    predictive_tests()
    print('All checks passed.')
