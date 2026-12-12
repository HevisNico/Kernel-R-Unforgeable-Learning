"""Small independent checks for the public construction and its variants."""
from itertools import combinations, product
from random import Random
from compiler import Circuit, bit, total, indexes


def decoder(v):
    return int(v & 3 == 3) ^ int(v & 12 == 12)


def check_decoder():
    """Find odd lifts, then verify every unary * bit correction as well."""
    lifts = {}
    for z in range(16):
        for target in range(2):
            fiber = [v for v in range(16) if decoder(v) == target]
            if target == decoder(z):
                support = (z,)
            else:
                support = next(vals for n in (1, 3, 5)
                               for vals in combinations(fiber, n) if total(vals) == z)
            assert total(support) == z and len(support) % 2 == 1
            lifts[z, target] = support
    cross = same = nonzero = 0
    for (x,a), gx in lifts.items():
        for h, level in product(range(4), range(16)):
            cor = total(((v ^ x) >> h & 1) & (v == level) for v in gx)
            if decoder(x) == a:
                assert cor == 0
            same += 1
            nonzero += cor
            for gy in lifts.values():
                assert not total(((v ^ x) >> h & 1) & (w == level)
                                 for v in gx for w in gy)
                cross += 1
    assert nonzero
    print('Decoder:',len(lifts),'lifts,',cross,'cross-slot cancellations,',
          nonzero,'nonzero corrections among',same,'same-slot tests.')


def check_gluing():
    """All partial fixings of <= 2 bits out of 6 disjoint two-bit blocks.

    Each local extension is a random quadratic plus a term vanishing
    on Y_j. A common quadratic is recovered even outside every Y_j.
    Test the whole degree-two space simultaneously via feature vectors.
    """
    q = 6
    bits = 2*q
    rows = list(range(bits))
    monomials = [0] + [1<<i for i in rows] + [(1<<i)|(1<<j)
                                                for i,j in combinations(rows,2)]
    features = [sum((int(x & m == m) << i) for i,m in enumerate(monomials))
                for x in range(1<<bits)]
    # For every block, Y_j imposes a 1 on its first bit.
    rng = Random(934)
    extra = [[rng.getrandbits(len(monomials)) for _ in range(1+bits)]
             for _ in range(q)]
    local = []
    for j in range(q):
        table = []
        for x,z in enumerate(features):
            if not ((x >> (2*j)) & 1):
                z ^= extra[j][0] ^ total(extra[j][i+1] for i in indexes(x))
            table.append(z)
        assert table != features
        local.append(table)
    tests = outside = cylinders = 0
    for b in range(3):
        for fixed in combinations(rows,b):
            good = [j for j in range(q) if 2*j not in fixed and 2*j+1 not in fixed]
            assert len(good)>2
            resets = []
            for n in range(1,len(good)+1):
                for I in combinations(good,n):
                    ones = sum(1<<(2*j) for j in I)
                    resets.append((~(3*ones),ones,I[-1]))
            free = [i for i in rows if i not in fixed]
            for fixed_bits in product(range(2),repeat=b):
                cylinders += 1
                offset = sum(y<<i for i,y in zip(fixed,fixed_bits))
                for vals in range(1<<len(free)):
                    x = offset | sum(1<<free[i] for i in indexes(vals))
                    rebuilt = 0
                    for keep,ones,j in resets:
                        y = (x & keep) | ones
                        rebuilt ^= local[j][y]
                    assert rebuilt == features[x]
                    tests += 1
                    outside += all(not ((x >> (2*j)) & 1) for j in good)
    print('Gluing:',len(monomials),'monomials,',cylinders,'cylinders,',tests,
          'point tests,',outside,'outside every available region.')


def check_sparse():
    """Compute (19) as gates, including cases with many active rows."""
    rng = Random(115)
    u,k = 5,2
    D = [sum(1<<i for i in I) for I in combinations(range(u),k)]
    H = {(I,J):rng.randrange(16) for I in D for J in D}
    C = Circuit(2*u)
    def side(base):
        return {I:C.times(*(C.raw(i+base) for i in indexes(I))) for I in D}
    left,right = side(0),side(u)
    wires = {(I,h):C.times(left[I],total(right[J] for J in D if H[I,J]>>h & 1))
             for I in D for h in range(4)}
    out = [total(wires[I,h] for I in D) for h in range(4)]
    values = []
    selected = many = mismatch = 0
    for v in range(1<<(2*u)):
        x,y = v % (1<<u),v>>u
        state = C.evaluate(v)
        observed = sum(bit(sig,state)<<h for h,sig in enumerate(out))
        expected = total(H[I,J] for I,J in H if x&I==I and y&J==J)
        assert observed == expected
        values.append(observed)
        bad = any(bit(sig,state) != int(x & I == I)*(observed>>h&1)
                  for (I,h),sig in wires.items())
        if x in D and y in D:
            selected += 1
            assert not bad and observed == H[x,y]
        if x.bit_count()>k and y.bit_count()>=k:
            many += 1
            mismatch += bad
    assert mismatch>0
    for i in range(2*u):
        for m in range(1<<(2*u)):
            if m>>i&1:
                values[m] ^= values[m^(1<<i)]
    degree = max(m.bit_count() for m,v in enumerate(values) if v)
    assert degree==2*k
    print('Sparse tables:',len(values),'inputs,',selected,'selected,',many,
          'with multiple possible row terms,',mismatch,
          'counterexamples to using the selected-cell formula there. Degree',degree)


def pad(v):
    return int(v&3==3) ^ int(v&12==12) ^ int(v&112==112)


def check_coordinates(count=9):
    """All 128 final masks on the 16 raw inputs, with varying pulse slots."""
    C = Circuit(4)
    code = C.pack([(2,4,8,16)])
    ports = (*code.pairs[0],*code.pairs[1],*code.triple)
    result = C.finish(code)
    S,final,width,payload = C.with_slots(result, count=count, ports=ports)
    rng = Random(37)
    offset = 4+count*(width+payload)
    assert S.m==offset+7
    for m,x in product(range(128),range(16)):
        inputs = x | (rng.getrandbits(offset-4)<<4) | (m<<offset)
        state = S.evaluate(inputs)
        assert bit(final.linear,state)==(int(x==15)^pad(m))
        assert final.value(state)==int(x==15)
        assert all(bit(sig,state)==(m>>i&1)
                   for i,sig in enumerate((*final.pairs[0],*final.pairs[1],
                                           *S.ops[-1][1:],final.pairs[2][1])))
    def graph_rank(shift):
        basis = {}
        for m in range(128):
            v = 1 | (m<<1) | ((pad(m)^shift)<<8)
            row = sum(1<<i for i,t in enumerate([1<<j for j in range(9)]
                      + [(1<<a)|(1<<b) for a,b in combinations(range(1,9),2)])
                      if v&t==t)
            while row:
                lead = row.bit_length()-1
                if lead not in basis:
                    basis[lead] = row
                    break
                row ^= basis[lead]
        return len(basis)
    ranks = tuple(map(graph_rank,(0,1)))
    assert ranks==(37,37)
    print(f'{count+7}-slot variant: 2,048 masked evaluations, both eight-coordinate graph ranks',ranks)


def check_law():
    """Every family on three points, with the empty loss always allowed."""
    witnesses = covers = 0
    for family,r in product(range(128), range(1,5)):
        losses = [0]+[1+i for i in indexes(family)]
        S = 7
        removed = []
        while S:
            hit = max(losses,key=lambda L:(L&S).bit_count())
            if r*(hit&S).bit_count()<S.bit_count():
                break
            removed.append(hit)
            S &= ~hit
        if S:
            assert all(r*(L&S).bit_count()<S.bit_count() for L in losses)
            witnesses += 1
        else:
            assert all(any(L>>j&1 for L in removed) for j in range(3))
            covers += 1
    print('Greedy alternatives:',witnesses,'strict residual laws and',covers,'covers.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check_decoder()
    check_gluing()
    check_sparse()
    check_coordinates()
    check_law()
