#!/usr/bin/env python3
"""Replay and conversion tests. Actual cells, no reset, nominal and fixed gain offsets."""
import numpy as np
from hybrid import WORDS, SLOT, PORTS, LESSONS, DEFAULT_CELL, load_cell, present, snapshot

lib = load_cell(DEFAULT_CELL)
Q = ('acd','abc')
S = ('a','c')

class Pair:
    def __init__(self, bit, seed=None):
        initial = np.tile(np.log([.3,1.2,.3]), (2,3,1))
        if seed is not None:
            initial[:,:,PORTS] += np.random.default_rng(seed).uniform(-.003,.003,(2,3,2))
        self.pair = [[lib.Cell(z=z.copy()) for z in group] for group in initial]
        self.j = 0
        for k in WORDS[bit]:
            self.slot((LESSONS[k],)*2)
        self.initial = snapshot(self.pair)
        doses = (self.initial[:,:,:3]-initial)/.6
        expected = [[3,0,3],[3,0,3],[2,0,3] if bit == 0 else [3,0,2]]
        assert np.max(abs(doses - np.array(expected))) < 1e-8

    def slot(self, masks):
        times = np.array([present(triple,mask,self.j*SLOT)
                          for triple,mask in zip(self.pair,masks)])
        self.j += 1
        assert min(c.minE for group in self.pair for c in group) > 0
        return times[:,2]

def conversion(bit, seed=None):
    p = Pair(bit, seed)
    start = p.initial
    pre = p.slot(Q)
    assert np.argmin(pre) == bit
    assert np.array_equal(snapshot(p.pair),start)
    expected = start.copy()
    expected[bit,2,PORTS[bit]] += .6
    gaps = []
    for call,replay in enumerate(("", "", "A","B","C","D","E","")):
        if replay:
            old = p.slot((LESSONS[replay],)*2)
            if seed is None and replay == 'A':
                assert abs(old[1-bit]-old[bit]-.08811156469) < 1e-9
        s = p.slot(S)
        assert np.flatnonzero(np.isnan(s)).tolist() == ([bit] if call == 0 else [])
        post = p.slot(Q)
        assert np.argmin(post) == bit
        assert np.max(abs(snapshot(p.pair)-expected)) < 1e-12
        gaps.append(post[1-bit] - post[bit])
        assert gaps[-1] > .134
        if seed is None:
            assert abs(post[bit] - (1.70414462954339 if call == 0 else 1.70414466113893)) < 1e-9
            assert abs(post[1-bit] - 1.85079152032342) < 1e-9
            if call <= 1:
                print(f'H{bit+1} S,Q call {call+1}: {post[0]:.12f} {post[1]:.12f}')
    print(f'H{bit+1} seed={str(seed):>4}  min converted gap {min(gaps):.9f}  one dose in eight calls')

def contiguous(bit):
    p = Pair(bit)
    eps = .073323436
    boundary = 1.8507915203234163 - eps
    events = []
    for call in range(5):
        reported = p.slot(('acd','acd')) + eps
        if np.any(reported < boundary):
            events.append('residual')
            continue
        for probe in (('a',''),('','a')):
            t = p.slot(probe)
            if np.isnan(t[0 if probe[0] else 1]):
                events.append('write')
                break
        else:
            events.append('default')
    assert events == (['write','residual','write','residual','default'] if bit == 0
                      else ['default']*5)
    print(f'H{bit+1} contiguous, max delay: {events}')


def equal_pattern(bit):
    # No counter survives between calls. Scan from the left each time.
    p = Pair(bit)
    traces = []
    calls = []
    for call in range(3):
        value = None
        for j in (0,1):
            a = p.slot(('a','') if j == 0 else ('','a'))[j]
            c = p.slot(('c','') if j == 0 else ('','c'))[j]
            if np.isnan(a) or np.isnan(c):
                assert np.isnan(a) != np.isnan(c)
                value = int(np.isnan(c))
                break
        p.slot(('ac','ac'))      # clear any residual before return
        calls.append(value)
        trace = []
        for mask in LESSONS.values():
            trace.append(p.slot((mask,mask)))
        traces.append(trace)
        doses = ((snapshot(p.pair)-p.initial)[:,:,PORTS]/.6).sum()
        assert abs(doses - min(2,call+1)) < 1e-10
    assert calls == [bit,bit,None]
    print(f'H{bit+1} equal replay, three calls (None denotes exhaustion): {calls}')
    return np.array(traces)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    for seed in [None,0,1,2,3]:
        for bit in (0,1):
            conversion(bit,seed)
    for bit in (0,1):
        contiguous(bit)
    assert np.max(abs(equal_pattern(0)-equal_pattern(1))) < 1e-9
    print('All ordinary output dates after matched writes agree to 1e-9.')
