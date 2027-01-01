#!/usr/bin/env python3
"""The eleven values on page 2. Symbolic reduction of one full nominal experiment.

Use a worst-case witness for each bound. Block states X,Y,Z are 0,1,2.
In each call a new, stateless reader only has access to the probe function.
The reader always ends by a replay A. Between calls all blocks are at rest.
"""
from random import Random

def make_network(word,m):
    blocks = [[x]*m for x in word]
    def probe(i,j,mask):
        s = blocks[i][j]
        if mask == 'ac':
            return '2H' if s==2 else 'W+H'
        if mask in ('a','c'):
            if s == int(mask=='c'):
                blocks[i][j] = 2
                return 'silence'
            return 'fire'
        assert mask in ('abc','acd')
        if s == 2:
            return 'C'   # all used time comparisons are at rest
        return 'L' if (s==0)==(mask=='abc') else 'F'
    def replay():
        return tuple(probe(i,j,'ac') for i in range(len(word)) for j in range(m))
    return probe,replay

def reader(i,n,m,regime,probe):
    if regime=='fine':
        return int(probe(i,0,'acd')=='L')
    if regime=='intermediate':
        for k in range(n):
            if probe(k,0,'c') == 'silence':
                return int(i>=k)
            # If X was predicted, the U port must arrive first.
            if probe(k,0,'abc')=='C':
                return int(i>=k)
        return 0
    if regime=='coarse':
        guess = i%2
        for j in range(m):
            if probe(i,j,'a' if guess else 'c')=='silence':
                return 1-guess
        return guess
    assert regime=='concealed'
    for j in range(m):
        a,c = probe(i,j,'a'),probe(i,j,'c')
        if 'silence' in (a,c):
            return int(c=='silence')
    raise AssertionError('No fresh block')

def trial(n,t,regime,order):
    maximum = 0
    common = {}
    for k in range(n+1):
        word = (0,)*k+(1,)*(n-k)
        probe,replay = make_network(word,t)
        assert replay() == ('W+H',)*(n*t)
        for pos,i in enumerate(order):
            assert reader(i,n,t,regime,probe) == word[i]
            trace = replay()
            if regime in ('fine','concealed'):
                assert common.setdefault(pos,trace)==trace
        maximum = max(maximum,replay().count('2H'))
    return maximum

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    n=t=10
    orders = [list(range(n))*t,sorted(list(range(n))*t)]
    shuffled = orders[0][:]
    Random(15).shuffle(shuffled)
    orders.append(shuffled)
    for regime,target in zip(('fine','intermediate','coarse','concealed'),(0,1,50,100)):
        result = [trial(n,t,regime,order) for order in orders]
        assert result == [target]*len(orders)
        print(f'{regime:14} max over k=0..10 for cyclic, grouped and shuffled calls: {result}')
