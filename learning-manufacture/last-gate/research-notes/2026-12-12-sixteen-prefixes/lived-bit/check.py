"""One deleted writer in M2. Python 3.10+, standard library only."""
from itertools import product, combinations
from collections import defaultdict, Counter
import json
from pathlib import Path


def build(n, formula, marked=1):
    """Signed integer literals. All label names and the schedule ignore polarity."""
    assert 1 <= marked <= n and all(len(c) <= 3 for c in formula)
    L, order, occ = {}, [], defaultdict(list)
    def put(name, *ports, early=False):
        assert name not in L and len(set(ports)) == len(ports)
        L[name] = frozenset(ports)
        if early:
            order.append(name)
    for b in (0, 1):
        put(f'A{b}', 'v', f'r{1-b}', early=True)
    for b in (0, 1):
        put(f'R{b}', f'r{b}', early=True)
    m = len(formula)
    for j in range(m+1):
        put(f'M{j}', f'a{j}', f'c{j}', f't{j}', early=True)
    for j, clause in enumerate(formula):
        if len(clause) == 3:
            put(f'B{j}', f'c{j}', f'e{j}')
            put(f'H{j}', f'h{j}', f'e{j}', early=True)
        for k, lit in enumerate(clause):
            assert 1 <= abs(lit) <= n
            slot = f'{j}.{k}'
            occ[abs(lit)].append(slot)
            put('Z'+slot, 'z'+slot, early=True)
    occ[marked].append('read')
    for slots in occ.values():
        for i, s in enumerate(slots):
            nxt = slots[(i+1) % len(slots)]
            put('T'+s, 'u'+s, 'w'+s, 'p0.'+s)
            put('F'+s, 'u'+s, 'w'+nxt, 'p1.'+s, early=True)
            put('P0.'+s, 'p0.'+s, early=True)
            put('P1.'+s, 'p1.'+s)
    for j, clause in enumerate(formula):
        for k, lit in enumerate(clause):
            s = f'{j}.{k}'
            cport = f'h{j}' if len(clause) == 3 and k else f'c{j}'
            put('Q'+s, cport, 'z'+s, f'p{int(lit>0)}.'+s, early=True)
    for b in (0, 1):
        put(f'N{b}', f'c{m}', f'r{b}', f'p{b}.read')
    put('L0', 'd', 'a0')
    for j in range(m):
        put(f'L{j+1}', f't{j}', f'a{j+1}')
    put(f'L{m+1}', f't{m}')
    order.extend(sorted(L.keys()-set(order)))
    put('D', 'd', early=True)
    assert len(set(L.values())) == len(L)
    assert max(map(len,L.values())) <= 3
    assert max(Counter(p for e in L.values() for p in e).values()) <= 3
    return L, (tuple(order), tuple(order[1::-1]+order[2:]))


def replay(L, order, omit=()):
    # An event reports the attempted ID and every changed port, including zero changes.
    U, log = set(), []
    for name in order:
        if name in omit:
            continue
        write = L[name] if U.isdisjoint(L[name]) else frozenset()
        log.append((name, write))
        U.update(write)
    return frozenset(U), tuple(log)


def expose(oracle, order):
    """Fixed order, fresh reset on each pass. No access to lesson supports."""
    seen, pending, passes = {}, list(order), 0
    while pending:
        passes += 1
        log = oracle(pending)
        for name, changes in log:
            if changes:
                seen[name] = changes
        pending = [i for i in pending if i not in seen]
    return seen, passes


def covers(L, universe):
    """Enumerate exact covers independently of the SAT encoding."""
    incident = {p: set() for p in universe}
    for name, ports in L.items():
        for p in ports:
            incident[p].add(name)
    clashes = {name: set.union(*(incident[p] for p in ports)) for name, ports in L.items()}
    def rec(todo, allowed, chosen):
        if not todo:
            yield frozenset(chosen)
            return
        names = min((incident[p] & allowed for p in todo), key=len)
        for name in sorted(names):
            yield from rec(todo-L[name], allowed-clashes[name], chosen+[name])
    yield from rec(universe, set(L), [])


def component(L, P, Q):
    """The exchange connected to D, retaining all other old writers."""
    old, new = P-Q, Q-P
    reached, stack = {'D'}, ['D']
    while stack:
        i = stack.pop()
        for j in (new if i in old else old) - reached:
            if L[i] & L[j]:
                reached.add(j)
                stack.append(j)
    return (P-reached) | (new & reached)


def expected(n, F, marked):
    return {a[marked-1] for a in product((0,1), repeat=n)
            if all(any(a[abs(x)-1] == (x>0) for x in c) for c in F)}


pass_counts = Counter()


def test(n,F,marked=1):
    L, orders = build(n,F,marked)
    W = frozenset.union(*L.values())
    P = []
    for b, order in enumerate(orders):
        assert len(order) == len(L) and set(order) == L.keys()
        end, log = replay(L, order)
        assert end == W and log[-1] == ('D', {'d'})
        assert replay(L, order[:-1])[0] == W-{'d'}
        assert replay(L, order[:4])[0] == {'v','r0','r1'}
        assert all(not w for name,w in log if name.startswith('Q'))
        seen, steps = expose(lambda o: replay(L,o)[1], order)
        assert seen == L and steps <= 7
        pass_counts[steps] += 1
        P.append({name for name,w in log if w})
    assert orders[0][2:] == orders[1][2:]
    assert replay(L,orders[0])[1][4:] == replay(L,orders[1])[1][4:]
    reduced = {k:e for k,e in L.items() if k != 'D'}
    got, count = set(), 0
    for Q in covers(reduced,W):
        count += 1
        b = int('A1' in Q)
        assert ('A0' in Q) != ('A1' in Q)
        assert ('N0' in Q) != ('N1' in Q) and f'N{b}' in Q
        got.add(b)
        for start in (0,1):
            C = component(L, P[start], Q)
            assert 'D' not in C and f'A{b}' in C and f'N{b}' in C
            assert sum(len(L[t]) for t in C) == len(W)
            assert frozenset.union(*(L[t] for t in C)) == W
        seq = list(orders[b][:2]) + sorted(Q-{'A0','A1'}) + sorted(reduced.keys()-Q-{'A0','A1'})
        assert len(seq) == len(reduced) and replay(L,seq)[0] == W
    assert got == expected(n,F,marked), (n,F,marked,got)
    return ''.join(map(str,sorted(got))) or '-', count


def instrument(n,F):
    """Recover every polarity from changes only, using the known unsigned layout."""
    L, orders = build(n,F)
    decoded = []
    for j,c in enumerate(F):
        row = []
        for k,x in enumerate(c):
            s = f'{j}.{k}'
            owner = f'H{j}' if len(c) == 3 and k else f'M{j}'
            drop = {owner,'Z'+s,'F'+s}
            writes = dict(replay(L,orders[0],drop)[1])
            row.append(abs(x) if writes['Q'+s] else -abs(x))
        decoded.append(tuple(row))
    assert tuple(decoded) == tuple(F)
    return sum(map(len,F))


def twin():
    left, orders = build(1,((-1,),))
    right, other = build(1,((1,),))
    assert orders == other
    assert [k for k in left if left[k] != right[k]] == ['Q0.0']
    witness = ('M0','Z0.0','F0.0')
    data, tests = {}, Counter()
    for b,order in enumerate(orders):
        for r in range(3):
            for drop in combinations(order,r):
                assert replay(left,order,drop) == replay(right,order,drop)
                tests[r] += 1
        assert replay(left,order,witness) != replay(right,order,witness)
    for b,L in enumerate((left,right)):
        def journal(o, drop=()):
            return [[i,sorted(p)] for i,p in replay(L,o,drop)[1]]
        W = frozenset.union(*L.values())
        R = {i:e for i,e in L.items() if i!='D'}
        Q, = list(covers(R,W))
        assert f'A{b}' in Q
        seq = list(orders[b][:2])+sorted(Q-{'A0','A1'})+sorted(R.keys()-Q-{'A0','A1'})
        assert replay(R,seq)[0]==W
        data[b] = dict(lessons={i:sorted(e) for i,e in L.items()},
            original=[journal(o) for o in orders], omissions=witness,
            probe=journal(orders[0],witness), repaired=journal(seq))
    Path(__file__).with_name('twins.json').write_text(json.dumps(data,indent=2)+'\n')
    print(f'Twins: {len(left)} lessons, {len(W)} ports, opposite unique repair bits.')
    print('Identical paired journals by omission count:',dict(tests), 'total',sum(tests.values()))
    print('Omit',witness,'and observe Q0.0:',*[sorted(dict(replay(L,orders[0],witness)[1])['Q0.0']) for L in (left,right)])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    twin()
    counts, total, probes = Counter(), 0, 0
    # Every subset of up to three distinct non-tautological clauses on 3 variables.
    clauses = [tuple(i*s for i,s in enumerate(row,1) if s)
               for row in product((-1,0,1),repeat=3)]
    for size in range(4):
        for F in combinations(clauses,size):
            probes += instrument(3,F)
            for marked in (1,2,3):
                bits,count = test(3,F,marked)
                counts[bits] += 1
                total += count
    print('Passes to expose all supports:',dict(sorted(pass_counts.items())))
    for F in [((1,1,-1),), ((-1,-1),(1,),(1,)), ((1,-2),(2,-1),(1,-2))]:
        test(2,F)
        instrument(2,F)
    print('Marked formulas:',sum(counts.values()),'orientations:',dict(counts))
    print('Repaired covers:',total,'literal probes:',probes)
    print('Three repeated-literal / repeated-clause checks passed separately.')
