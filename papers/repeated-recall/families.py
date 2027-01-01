#!/usr/bin/env python3
"""All nonempty families through four bits. Python >= 3.10, no dependencies."""
from functools import lru_cache
from math import comb

def check(n):
    cube = range(1 << n)
    full = (1 << len(cube))-1
    ones = [sum(1 << x for x in cube if x >> i & 1) for i in range(n)]

    @lru_cache(None)
    def tree(mask):
        if not mask & (mask-1):
            return 0,-1,-1
        candidates = []
        for i,col in enumerate(ones):
            y = col & mask
            if y and y != mask:
                lo,hi = tree(mask^y)[0],tree(y)[0]
                candidates.extend(((max(lo,1+hi),i,0),(max(1+lo,hi),i,1)))
        return min(candidates)

    # X=0,Y=1,Z=2. Query the strong port of the guess, then if it fired
    # compare the paired response to discriminate Z from the guess.
    def ask(state,guess):
        if state == 1-guess:
            return 1-guess,2,1
        time_label = 'C' if state == 2 else 'L'
        return (1-guess if time_label == 'C' else guess),state,0

    def tour(family,states):
        paid = code = depth = 0
        node = family
        while node & (node-1):
            _,i,g = tree(node)
            reply,states[i],cost = ask(states[i],g)
            paid += cost
            code |= (reply ^ g) << depth
            depth += 1
            node &= ones[i] if reply else ~ones[i]
            assert depth <= n
        return node,paid,code

    def volume(r):
        return sum(comb(n,j) for j in range(min(r,n)+1))

    count = 0
    values = [[0]*(n+1) for _ in range(3)]
    dists = [[(x^z).bit_count() for x in cube] for z in cube]
    for family in range(1,full+1):
        words = tuple(x for x in cube if family >> x & 1)
        d = tree(family)[0]
        r = min(max(row[x] for x in words) for row in dists)
        v = sum(0 < (family & col) < family for col in ones)
        assert 0 <= d <= r <= v <= n
        count += int(d < r)
        for tab,cost in zip(values,(d,r,v)):
            tab[cost] = max(tab[cost],len(words))
        codes = set()
        patterns = set()
        for x in words:
            states = [x >> i & 1 for i in range(n)]
            leaf,paid,code = tour(family,states)
            assert leaf == 1 << x and paid == code.bit_count() <= d
            assert code not in codes
            codes.add(code)
            old = states.copy()
            pattern = tuple(i for i,s in enumerate(old) if s == 2)
            assert pattern not in patterns and len(pattern) == paid
            patterns.add(pattern)
            assert tour(family,states) == (leaf,0,code) and states == old
        assert max(y.bit_count() for y in codes) == d
    for table in values:
        for i in range(1,n+1):
            table[i] = max(table[i],table[i-1])
    for t in (1,2,3):
        for B in range(t*n+1):
            k = min(n,B//t)
            assert values[0][min(n,B)] == volume(B)
            assert values[1][k] == volume(k)
            assert values[2][k] == 2**k
    print(f'n={n}: families={full}, D<r={count}, maxima (D,r,v)={values}')
    return full

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    print('Families tested:',sum(check(n) for n in range(1,5)))
