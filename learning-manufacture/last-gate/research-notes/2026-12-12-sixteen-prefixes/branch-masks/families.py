"""Example families and the mask reduction. Variables start at 1."""
from itertools import combinations


def guards(k,version='flip',swap=False):
    if k < 3 or version not in ('direct','flip','blocked','mixed','opposite'):
        raise ValueError('Expected k >= 3 and direct, flip, blocked, mixed or opposite')
    m = -1 if swap else 1
    numbers = iter(range(2, 2+(k+1)*(2*k+2)))
    clauses, cols, groups = [], [], []
    for _ in range(k+1):
        d,z,b,c = (next(numbers) for j in range(4))
        x = [next(numbers) for j in range(k)]
        y = [next(numbers) for j in range(k-2)]
        cols.append(x)
        groups.append((d,z,b,c,x,y))
        # Choose the escape d or at least one of the k colors.
        clauses.append((d,x[0],y[0]))
        for j in range(1,k-2):
            clauses.append((-y[j-1],x[j],y[j]))
        clauses.append((-y[-1],x[-2],x[-1]))
        clauses.extend((-d,-v) for v in x)
        clauses.extend([(m,-d,z),(m,-z,b),(m,-b,-d),(m,-b,c)])
        if version=='opposite':
            e = 1+(k+1)*(2*k+2)+len(cols)
            clauses.extend([(m,-c,e),(m,-e,z),(-m,z,c)])
        tail = {'direct':(-z,c), 'flip':(-z,-c), 'opposite':(-z,-c), 'blocked':(d,b), 'mixed':(d,b if len(cols)%2 else -b)}[version]
        clauses.append((-m,*tail))
    for a,h in combinations(cols,2):
        clauses.extend((-u,-v) for u,v in zip(a,h))
    return dict(clauses=clauses,mark=1),groups


def triangles():
    def g(x,a,b,c,d,relax=False):
        return [(-x,a),(-a,b),(-b,-x),(x,c),(-c,d),(-d,-x if relax else x)]
    def joined(left,right,m):
        rows=[(m,*r) for r in left]+[(-m,*r) for r in right]
        return dict(clauses=rows,mark=m)
    yield joined(g(1,2,3,4,5)+[(-1,-2)],[(-1,3)],6)
    for flip in (False,True):
        yield joined(g(1,2,3,4,5,flip),g(6,2,4,3,5,not flip),7)


def reduction(F,k=4):
    """Reduce 3-SAT to width-w mask existence, k > w >= 3."""
    if k < 4:
        raise ValueError('Expected k >= 4')
    obj, groups = guards(k)
    # Keep only the shared coloring constraints.
    rows = [r for r in obj['clauses'] if 1 not in r and -1 not in r]
    rows.extend((1,-d) for d,z,b,c,x,y in groups)
    top = max(abs(a) for r in rows for a in r)
    g,r,t = top+1,top+2,top+3
    rows.extend([(1,-g),(1,-r),(-g,t),(-1,g,r)])
    variables = sorted({abs(a) for clause in F for a in clause})
    ren = {v:t+j+1 for j,v in enumerate(variables)}
    rows.extend((1,-v) for v in ren.values())
    ys = []
    for j,c in enumerate(F):
        if len(c)!=3 or 0 in c:
            raise ValueError('Expected three literals per clause')
        a,b,h = [ren[abs(v)] if v>0 else -ren[abs(v)] for v in c]
        y=t+len(ren)+j+1
        rows.extend([(1,-y),(-r,a,y),(-y,b,h)])
        ys.append(y)
    return dict(clauses=rows,mark=1),(g,r,t,ren,ys),groups
