"""Reproduce the checks in the note. Run python3 -B verify.py, no dependencies."""
from collections import Counter
from itertools import permutations, product
from random import Random
from cell import event, play, History

def solutions(n, cnf):
    # Independent truth table on the source, without any gate or schedule code.
    return {x for x in product((0, 1), repeat=n)
            if all(any(x[abs(l)-1] == (l > 0) for l in c) for c in cnf)}


def micro():
    A, B, T = event('A', 'h', 'p'), event('B', 'h'), event('T', 'p')
    assert all(play(p)[0] == {'h', 'p'} for p in permutations((A, B, T)))
    assert play([B,A])[0] == {'h'} and play([A,B])[0] == {'h','p'}
    assert play([B,A,T])[1] == (0,1,0) and play([A,B,T])[1] == (0,1,1)
    print('Three lessons | 6 permutations, one endpoint. With T last: 010 and 011.')


def brute():
    total = 0
    for literal in (1, -1):
        for reads in [(), (1,)]:
            m = History(1, [(literal,)], reads)
            for late in (False, True):
                hits = Counter()
                survivors = set()
                for bits in product((0,1), repeat=m.npairs+m.nclean):
                    # Enumerate every orientation, even if it breaks every consistency rule.
                    order = m.schedule(bits, late)
                    state, trace, doses, writers = play(order)
                    total += 1
                    assert state == m.ports and sum(doses) == len(m.ports)
                    if trace[:len(m.prefix(late))] == m.prefix(late):
                        hits[trace[len(m.prefix(late)):]] += 1
                        survivors.add(bits)
                allow = [(0,(0,))] + [(1,x) for x in product((0,1),repeat=1)
                                        if late or x in solutions(1, [(literal,)])]
                assert hits == Counter((s,)+tuple(x[j-1] for j in reads) for s,x in allow)
                assert survivors == {m.choices(m.labels(s,x)) for s,x in allow}
    print(f'Unrestricted private swaps | {total:,} schedules, both signs, both clock orders, one and two tags.')


def coherent():
    # Enumerate all gate labels, including false labels, with variable rings constant.
    # After the tests fire, paired singleton cleanup is forced for an accepted log.
    total = 0
    for cnf in [[],[()],[(1,),(-1,)],[(1,2,-1)],[(1,1),(2,-2)],[(1,2),(-2,1)]]:
        m = History(2,cnf,(1,2))
        good = solutions(2,cnf)
        for late in (False,True):
            seen = Counter()
            for a in product((0,1), repeat=2+1+len(m.gates)):
                bits = m.choices([0,*a])
                W, log, _, _ = play(m.schedule(bits,late))
                total += 1
                assert W == m.ports
                if log[:-3]==m.prefix(late):
                    seen[log[-3:]] += 1
            expected = [(0,0,0)] + [(1,*x) for x in product((0,1),repeat=2) if late or x in good]
            assert seen == Counter(expected)
    print(f'Free internal labels | {total:,} runs, including empty inputs, contradictions and repeated variables.')


def compare(n,cnf,reads=()):
    m = History(n,cnf,reads)
    good = solutions(n,cnf)
    observed = [Counter(), Counter()]
    ref = m.replay(0,(0,)*n)[2]
    varies = {2*i for i in m.tags}
    cut = 2*m.npairs+len(m.tests)
    count = 0
    for x in product((0,1),repeat=n):
        for s in [0,1]:
            a = m.labels(s,x)
            bits = m.choices(a)
            both = []
            for late in [False,True]:
                order = m.schedule(bits,late)
                W, log, gains, writers = play(order)
                count += 1
                assert W == m.ports and sum(gains) == len(W)
                valid = log[:-len(m.tail)] == m.prefix(late)
                assert valid == ((not any(x)) if not s else (late or x in good))
                suffix = (s,) + tuple(x[i-1] for i in reads)
                assert log[-len(m.tail):] == suffix
                expect = [m.C,m.D] if not late else [m.D,m.C]
                assert order[cut:cut+2] == expect
                if valid:
                    before = play(order[:-len(m.tail)])[0]
                    empty = set().union(*(e.ports for e,b in zip(m.tail,suffix) if not b))
                    assert before == m.ports - empty
                    observed[int(late)][suffix] += 1
                    if not late:
                        diff = {i for i,(u,v) in enumerate(zip(ref,gains)) if u!=v}
                        assert diff <= varies.union(range(len(order)-len(m.tail),len(order)))
                        if not reads:
                            # Count every preterminal dose except the first slot of the tag pair.
                            assert gains[2*m.tags[0]] == 2+s
                            assert sum(gains[:-1]) == len(W)-1+s
                            assert log[-1] == (sum(gains[:-1]) - len(W) + 1)
                both.append((order,writers,valid,log))
            early, late = both
            assert early[0][:cut]==late[0][:cut] and early[0][cut+2:]==late[0][cut+2:]
            if early[2]:
                assert early[1]==late[1]
                assert early[3][:cut]==late[3][:cut] and early[3][cut+2:]==late[3][cut+2:]
            if s and x not in good:
                assert late[2] and not early[2]
                assert early[3][cut:cut+2] == (0,1)
                assert late[3][cut:cut+2] == (0,1)
                # The late writer sets still give static exact covers in the early instance.
                assert 'D' in late[1] and 'C' not in late[1]
    for i,words in enumerate([good, list(product((0,1),repeat=n))]):
        expected = Counter((1,)+tuple(x[j-1] for j in reads) for x in words)
        expected[(0,)*(1+len(reads))] += 1
        assert observed[i]==expected
    return count, observed, m


def family():
    rng = Random(76501)
    total, shuffled, cases = 0, 0, 0
    for n in range(1,6):
        formulas = [[], [()], [(1,),(-1,)], [(1,)], [(-1,)], [(1,-1)]]
        for _ in range(12):
            formulas.append([tuple(rng.choice((-1,1))*rng.randint(1,n)
                                   for _ in range(rng.randint(1,3))) for _ in range(rng.randint(1,7))])
        for cnf in formulas:
            for reads in [(),tuple(range(1,n+1))]:
                nr, obs, m = compare(n,cnf,reads)
                total += nr
                for _ in range(3):
                    order = m.lessons.copy()
                    rng.shuffle(order)
                    assert play(order)[0] == m.ports
                    shuffled += 1
            cases += 1
    print(f'Independent CNF comparison | {cases} cases, {total:,} scheduled runs, {shuffled} arbitrary shuffles.')


def sixteen():
    cnf = [(i,5*a,6*b) for i in range(1,5) for a,b in product((-1,1),repeat=2)]
    count, (early, late), m = compare(6,cnf,(1,2,3,4))
    assert early == Counter({(0,0,0,0,0):1, (1,1,1,1,1):4})
    assert all(late[(1,*p)] == 4 for p in product((0,1),repeat=4))
    print(f'PR 63 | {count} scheduled runs, {len(m.ports):,} ports, {len(m.lessons):,} lessons, {len(m.gates)} gates.')
    print('Active histories by four-bit prefix (0000 through 1111), one fixed curriculum:')
    for label, obs in [('C before D',early),('D before C',late)]:
        print(label, [obs[(1,*p)] for p in product((0,1),repeat=4)])
    _, (e,l), g = compare(6,cnf)
    assert e==Counter({(0,):1,(1,):4}) and l==Counter({(0,):1,(1,):64})
    print(f'Single marker | {len(g.ports):,} ports, {len(g.lessons):,} lessons. Compatible orders: 1 + 4 early, 1 + 64 late.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    micro()
    brute()
    coherent()
    family()
    sixteen()
    print('All checks passed.')
