"""Small exact checks for the two stopping rules. Requires Python 3.10+."""
from itertools import product


def bits(n):
    return (1 << n)-1


def runs(n,mask):
    start = None
    for pos in range(n+1):
        if (mask >> pos) & 1:
            if start is None:
                start = pos
        elif start is not None:
            yield bits(pos)^bits(start)
            start = None


def inspect(n,A,B,r):
    # Test a left end in A and a right end in B, in the common coordinates.
    I = bits(n)
    U,V = I^A,I^B
    j = (U & -U).bit_length()-1 if U else n
    i = n-V.bit_length()
    if i+j > n:
        return None
    L,P = bits(j),I^bits(n-i)
    w,g = (A&P).bit_count(),(B&L).bit_count()
    C = bits(r)
    top = I^bits(n-r)
    E = I
    F = I
    for h in range(r+1):
        E &= ~(V >> h)
        F &= ~(U << h)
    assert (E & top) == (P & top)
    assert (F & C) == (L & C)
    free_cost = (A&E&~top).bit_count()+(B&F&~C).bit_count()
    cross = min((A&P&top).bit_count(),(B&L&C).bit_count())
    assert (A&E).bit_count()+(B&F).bit_count() >= free_cost+2*cross
    # Short words use a range of positive span/contact thresholds to
    # exercise both flags. The paper's parameters are asymptotic.
    internals = [t for t in runs(n,B^P) if t.bit_count()>r]
    assert bool(internals) == (E != P)
    overlap = max(((t & L).bit_count() for t in internals),default=0)
    if internals:
        t = internals[0]
        core = E|t
        assert core.bit_count() == E.bit_count()+r
        assert core & ~B == 0
        assert E.bit_count()-i+r >= max(z.bit_count() for z in internals)
        for t in internals:
            low = t & bits((t & -t).bit_length()-1+r)
            assert low.bit_count() == r and not low & P
            if (P|low) & L:
                assert not C & ~(P|low|L)
        if core & L:
            assert not C & ~(core|L)
        assert overlap >= min(r,(core&L).bit_count())
    largest = max((t.bit_count() for t in internals if t&L),default=0)
    # All threshold pairs for the *same* run with overlap at least one.
    flags = 0
    if E.bit_count() >= r:
        for t in internals:
            for span in range(1,t.bit_count()+1):
                flags |= bits((t&L).bit_count()) << (span*n)
    return flags, cross, w, g, largest


def verify():
    count = transitions = jumps = 0
    for n in range(2,8):
        I = bits(n)
        table = {}
        for A,B in product(range(I+1),repeat=2):
            data = [inspect(n,A,B,r) for r in range(1,n+1)]
            if data[0] is not None:
                table[A,B] = data
                count += n
        for (A,B),data in table.items():
            for new in [(A|1<<t,B) for t in range(n) if not A>>t & 1] + [
                    (A,B|1<<t) for t in range(n) if not B>>t & 1]:
                if new not in table:
                    continue
                other = table[new]
                for r,(flags,c,w,g,largest) in enumerate(data):
                    assert other[r][1] >= c
                    for nf,_,nw,ng,nl in other[:r+1]:
                        assert not flags & ~nf
                        assert nw>=w and ng>=g and nl>=largest
                        transitions += 1
                        jumps += int(nw>w+1 or ng>g+1)
    print('Disjoint ends, hidden digits and contacts',count)
    print('Guard transitions at nonincreasing precision',transitions)
    print('Transitions growing an end count by at least two',jumps)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    verify()
    print('PASS. These are finite checks of the combinatorial steps.')
