"""Reconstruct compatible histories from port incidence, public blocks and terminal pins.

The decoder sees no variable names, formula, gate types, source order or private swaps.
Its interface is the protocol in the paper. It assumes correctly formed blocks.
"""
from collections import defaultdict
from dataclasses import dataclass
from itertools import product, chain
from random import Random


@dataclass
class Blocks:
    choices: list
    tests: list
    clock: list
    clear: list
    fixed: list
    tags: list


def anonymize(m, late=False, seed=31291, shuffle_tests=True):
    # This function is the encoder. No semantic metadata is passed to the decoder.
    rng = Random(seed)
    ports = sorted(m.ports)
    rng.shuffle(ports)
    ids = {p: i for i,p in enumerate(ports)}
    def hide(e):
        return tuple(sorted(ids[p] for p in e.ports))
    def scramble(rows):
        rows = list(rows)
        rng.shuffle(rows)
        return rows
    def pairs(xs):
        return scramble([scramble(map(hide,pair)) for _,pair in xs])
    clock = [hide(m.C),hide(m.D)]
    return Blocks(pairs(m.pairs),(scramble if shuffle_tests else list)(map(hide,m.tests)),
                  clock[::-1] if late else clock,pairs(m.clean),
                  scramble(map(hide,m.fixed)),list(map(hide,m.tail)))


def signed(lit, bits):
    return bits[abs(lit)] ^ int(lit < 0)


class Public:
    def __init__(self, blocks):
        self.b = b = blocks
        self.n = n = len(b.choices)
        own = defaultdict(list)
        for i,(a,c) in enumerate(b.choices,1):
            assert set(a) & set(c)
            for p in a:
                own[p].append(-i)
            for p in c:
                own[p].append(i)
        edges = defaultdict(list)
        def exactly_one(u,v):
            flip = 1 ^ int(u<0) ^ int(v<0)
            edges[abs(u)].append((abs(v),flip))
            edges[abs(v)].append((abs(u),flip))
        for (p,) in b.fixed:
            u,v = own[p]
            exactly_one(u,v)
        for (p,), (q,) in b.clear:
            (u,), (v,) = own[p], own[q]
            exactly_one(u,v)
        # One independent Boolean variable per connected component after parity checks.
        self.mapping = mp = {}
        k = 0
        for i in range(1,n+1):
            if i in mp:
                continue
            k += 1
            mp[i] = k
            stack = [i]
            while stack:
                a = stack.pop()
                for j,flip in edges[a]:
                    lit = -mp[a] if flip else mp[a]
                    if j not in mp:
                        mp[j] = lit
                        stack.append(j)
                    assert mp[j] == lit
        self.k = k
        def rail(p):
            (lit,) = own[p]
            return mp[abs(lit)] if lit>0 else -mp[abs(lit)]
        self.tags = [rail(p) for (p,) in b.tags]
        self.rows = [tuple(map(rail,test)) for test in b.tests]
        clock = next(e for e in b.clock if len(e)==1)
        if b.clock[0] != clock:
            self.rows.append(tuple(rail(p) for p in b.clock[0] if p!=clock[0]))

    def count(self, pins=()):
        """Count histories, return one component assignment and peak live neighbours."""
        assert len(pins)<=len(self.tags) and all(t in (0,1) for t in pins)
        rows = self.rows + [(v if t else -v,) for v,t in zip(self.tags,pins)]
        factors = []
        for row in rows:
            scope = tuple(sorted(set(map(abs,row))))
            tab = {}
            for values in product((0,1), repeat=len(scope)):
                x = dict(zip(scope,values))
                tab[values] = int(any(signed(l,x) for l in row))
            factors.append((scope,tab))
        remain = set(range(1,self.k+1))
        saved, peak = [], 0
        while remain:
            neighbours = {x:set() for x in remain}
            for scope,_ in factors:
                for x in scope:
                    neighbours[x].update(scope)
            v = min(remain,key=lambda x:(len(neighbours[x]-{x}),x))
            adj = tuple(sorted(neighbours[v]-{v}))
            peak = max(peak,len(adj))
            bucket = [(s,t) for s,t in factors if v in s]
            factors = [(s,t) for s,t in factors if v not in s]
            tab, back = {}, {}
            for key in product((0,1), repeat=len(adj)):
                a = dict(zip(adj,key))
                total = 0
                for bit in (0,1):
                    a[v] = bit
                    weight = 1
                    for scope, table in bucket:
                        weight *= table[tuple(a[x] for x in scope)]
                        if not weight:
                            break
                    if weight:
                        back[key] = bit
                    total += weight
                tab[key] = total
            remain.remove(v)
            saved.append((v,adj,back))
            factors.append((adj,tab))
        count = 1
        for scope,table in factors:
            assert not scope
            count *= table[()]
        if not count:
            return 0,None,peak
        ans = {}
        for v,scope,table in reversed(saved):
            ans[v] = table[tuple(ans[x] for x in scope)]
        return count,ans,peak

    def recover(self, ans):
        """Return and independently replay a fully ordered list of public lessons."""
        b = self.b
        order, state, log = [],set(),[]
        def step(e, expected=None):
            order.append(e)
            fire = int(not state.isdisjoint(e))
            if expected is not None:
                assert expected == fire
            if not fire:
                state.update(e)
            log.append(fire)
        for i,pair in enumerate(b.choices,1):
            first = signed(self.mapping[i],ans)
            step(pair[first],0)
            step(pair[1-first],1)
        for test in b.tests:
            step(test,1)
        for e in b.clock:
            step(e,int(len(e)>1))
        for pair in b.clear:
            k = int(pair[0][0] in state)
            step(pair[k],0)
            step(pair[1-k],1)
        for e in b.fixed:
            step(e,1)
        for tag in b.tags:
            step(tag)
        assert state == set(chain.from_iterable(order))
        assert tuple(log[-len(b.tags):]) == tuple(signed(x,ans) for x in self.tags)
        return order,tuple(log)
