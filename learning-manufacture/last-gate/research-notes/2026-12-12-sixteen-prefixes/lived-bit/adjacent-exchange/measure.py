"""One recorded response during cleanup versus later access to the whole endpoint."""
from itertools import product
from cell import History, play, event
from verify import solutions


def read_live(m, order):
    """Use the two existing cleanup contacts for the result occurrence of C.

    They are scheduled in the named order (result, complement). Save only the
    first answer. Their combined effect on the cell is identical in either order.
    """
    s_rail = next(p for p in m.C.ports if p.startswith('N') and m.pairs[int(p[1:])][0] == m.s)
    port, = m.C.ports - {'d',s_rail}
    other = ('N' if port[0]=='P' else 'P') + port[1:]
    i = next(i for i,e in enumerate(order) if e.ports in ({port},{other}))
    copy = order.copy()
    if copy[i].ports != {port}:
        copy[i],copy[i+1]=copy[i+1],copy[i]
    assert copy[i].ports == {port} and copy[i+1].ports == {other}
    assert play(copy[:i+2])[0] == play(order[:i+2])[0]
    W, log, doses, writers = play(copy)
    original = play(order)
    assert W==original[0] and writers==original[3]
    assert original[1][:i]==log[:i] and original[1][i+2:]==log[i+2:]
    assert log[i+1] == 1-log[i]
    return log[i], i, port, other


def measure():
    F = [(i,5*a,6*b) for i in range(1,5) for a,b in product((-1,1),repeat=2)]
    cases = [(6,F),(1,[(1,)]),(1,[(-1,)]),(1,[]),(1,[()]),(2,[(1,),(-1,)])]
    total=0
    for n,cnf in cases:
        m=History(n,cnf)
        sol=solutions(n,cnf)
        views,events=set(),set()
        for x in product((0,1),repeat=n):
            bits=m.choices(m.labels(1,x))
            late=m.schedule(bits,True)
            W,trace,doses,_=play(late)
            assert trace[:-1]==m.prefix(True)
            views.add((frozenset(W),trace,doses,tuple(len(e.ports) for e in late)))
            answer,i,_,_=read_live(m,late)
            early=m.schedule(bits,False)
            passed = play(early)[1][:-1]==m.prefix()
            assert answer==passed==(x in sol)
            events.add(answer)
            total+=1
        assert len(views)==1
        if n==6:
            assert len(events)==2
            print('PR 63 | 64 active late orders, one endpoint, one full response and dose record.')
            print(f'One recorded response at slot {i+1} predicts all 64 exchanges, {len(sol)} pass.')
            print('State restored after the pair, same writers, all later responses unchanged.')
    print(f'Live reading | {total} orders checked, including signed outputs and constant formulas.')


def many_queries(n):
    # Independent copies of the 1-variable experiment. Each marked swap is a query.
    m=History(1,[(1,)])
    blocks = [[event(str(j)+'/'+e.name,*(str(j)+'/'+p for p in e.ports))
               for e in m.schedule(m.choices(m.labels(1,[bit])),True)]
              for j in range(n) for bit in (0,1)]
    first = 2*m.npairs+len(m.tests)
    views,answers=set(),set()
    for x in product((0,1),repeat=n):
        order=[e for j,b in enumerate(x) for e in blocks[2*j+b]]
        W,trace,doses,_=play(order)
        views.add((frozenset(W),trace,doses))
        result=[]
        for j in range(n):
            i=j*len(m.lessons)+first
            swap=order.copy()
            swap[i],swap[i+1]=swap[i+1],swap[i]
            target=trace[:i]+(1,0)+trace[i+2:]
            result.append(int(play(swap)[1]==target))
        assert tuple(result)==x
        answers.add(tuple(result))
    assert len(views)==1 and len(answers)==2**n
    print(f'Deferred choice | {n} possible queries, {len(answers)} answer vectors, {len(views)} common view.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    measure()
    many_queries(8)
    print('All measurement checks passed.')
