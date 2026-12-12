"""Exhaustive selector checks and finite mixed-position lower bounds.

All labels are zero-based. The first pair compares axes 0,1. The second
pair compares axes 2,3. Affine relabeling of a selector is unnecessary.
"""
from itertools import product, combinations_with_replacement
from collections import deque


def make_tables(a,b,fa,fb):
    c = min(i for i in range(4) if i not in (a,b))
    g = sum(1<<s for s in range(16)
            if (s>>a)&1 == fa and (s>>b)&1 == fb)
    return g, g & columns[c]


def choose(inp):
    a = 0 if inp[0][1][0]==inp[1][1][1] else 1
    b = 2 if inp[2][1][2]==inp[3][1][3] else 3
    return make_tables(a,b,inp[a][0],inp[b][0])


def quadratic(gh,j):
    g,_ = gh
    return (g>>15 & 1) & (1 ^ (g>>(15^(1<<j)) & 1))


def reduce_column(x,pivots):
    while x and x.bit_length() in pivots:
        x ^= pivots[x.bit_length()]
    return x


columns = [sum(1<<s for s in range(16) if s>>i&1) for i in range(4)]


def check_tables():
    pairs=set()
    for a,b,fa,fb in product(range(2),range(2,4),range(2),range(2)):
        g,h = make_tables(a,b,fa,fb)
        pairs.add((g,h))
        pivots = {}
        for u,v in combinations_with_replacement([65535,*columns,g,h],2):
            col = reduce_column(u&v,pivots)
            if col:
                pivots[col.bit_length()] = col
        assert len(pivots)==14
        exposed = sum(1<<s for s in range(16) if not reduce_column(1<<s,pivots))
        assert g==exposed and g.bit_count()==4
    print('Selector:',len(pairs),'pairs, rank 14, each exposed plane exact.')


def variations(M,j,d,other,flags):
    # Enumerate exactly the relevant data of three anchors. The other
    # pair's comparison is encoded by other (0 for equal). Three bits
    # specify all possible anchor values. No further data affect a table.
    opp = j^1
    u,v = (0,1) if j>=2 else (2,3)
    anchors = [None]*4
    for i,flag,label in zip((opp,u,v),flags,(d,0,other)):
        anchors[i]=(flag,(label,)*4)
    for y in range(M):
        tables = []
        for f in range(2):
            anchors[j]=(f,(y,)*4)
            tables.append(choose(anchors))
        yield y,tables


def check_slices(M):
    tested=0
    for j,d,other,flags in product(range(4),range(M),range(2),product(range(2),repeat=3)):
        act = set()
        for y,tables in variations(M,j,d,other,flags):
            wins = (y==d) ^ bool(j%2)
            if wins:
                act.add(tuple(tables))
                assert tables[0]!=tables[1]
            else:
                assert tables[0]==tables[1]
            if all(flags):
                assert tuple(quadratic(t,j) for t in tables)==(0,int(wins))
            tested+=1
        assert len(act)==1

    # Compare the XOR of all M test sections with the OR of the first
    # two at an even position (one-based). Quantify over all label tuples.
    labels = list(product(range(M),repeat=4))
    masks=[]
    for j in range(4):
        testrows = [dict((y,quadratic(ts[1],j))
                         for y,ts in variations(M,j,d,0,(1,1,1))) for d in range(M)]
        for y in labels:
            assert sum(r[y[j]] for r in testrows)%2==1
            if j%2:
                assert testrows[0][y[j]] | testrows[1][y[j]]
        masks.extend(sum(row[y[j]]<<i for i,y in enumerate(labels)) for row in testrows)

    # Shortest XOR from the entire set of possible nonzero differences
    # across four positions. Masks also cover nonsound postprocessing.
    goal = (1<<len(labels))-1
    seen = {0}
    queue = deque([(0,0)])
    while queue:
        v,cost = queue.popleft()
        if v==goal:
            break
        for mask in masks:
            if v^mask not in seen:
                seen.add(v^mask)
                queue.append((v^mask,cost+1))
    else:
        raise AssertionError("Goal unreachable")
    assert cost==M
    print('M =',M,'anchor comparisons',tested,'label tuples',len(labels),
          'minimum mixed XOR',cost,'OR upper bound 2.')


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check_tables()
    for number in (2,4,6):
        check_slices(number)
