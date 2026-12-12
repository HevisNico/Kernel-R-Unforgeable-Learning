"""Deterministic stress families. Only pass clauses and prefixes to the solver."""
from itertools import combinations, product
from random import Random

def parity_case(target=11):
    F = []
    for i in range(4):
        a,b,c,u,v,w,t = range(5+i*7,12+i*7)
        for row in [(a,b,u),(u,c,w),(b,c,v),(v,a,t),(w,t,i+1)]:
            p = (target>>i)&1 if row[-1]==i+1 else 0
            F.extend(tuple(-v if b else v for b,v in zip(bits,row))
                     for bits in product((0,1), repeat=3) if sum(bits)%2!=p)
    return F

def colors(k=6, target=11, shadow=False, seed=630):
    """Four guarded colorings. A wrong bit activates the obstruction.
    A right bit equates the extra vertex with a chosen existing vertex.
    """
    F = []
    n = 4
    for bit in range(4):
        mark = bit+1 if target>>bit & 1 else -(bit+1)
        count = (2*k if shadow else k)+1
        groups = [tuple(n+i*k+c+1 for c in range(k)) for i in range(count)]
        n += count*k
        for X in groups:
            F.append(X)
            F.extend((-a,-b) for a,b in combinations(X,2))
        def edge(i,j,guard=()):
            F.extend(guard+(-a,-b) for a,b in zip(groups[i],groups[j]))
        for i,j in combinations(range(k),2):
            edge(i,j)
            if shadow:
                edge(i,k+j)
                edge(j,k+i)
        offset = k if shadow else 0
        for i in range(k):
            edge(offset+i,-1,(mark,))
        for a,b in zip(groups[offset],groups[-1]):
            F.extend([(-mark,-a,b),(-mark,a,-b)])
    rng = Random(seed)
    perm = list(range(5,n+1))
    rng.shuffle(perm)
    mapping = [0,1,2,3,4]+perm
    rng.shuffle(F)
    return [tuple(mapping[abs(x)] * (1 if x>0 else -1)
                  for x in rng.sample(c,len(c))) for c in F]

def disjunctive():
    # Prefix 0 permits both x5 values. Each other prefix allows exactly one.
    # No single alternative covers prefix 0 but two together do.
    F = []
    for j in range(1,16):
        guard = tuple(-i if j>>(i-1)&1 else i for i in range(1,5))
        lit = 5 if j%2 else -5
        F.append(guard+(lit,))
    # Force neither value via propagation and never give away a unit witness.
    F.extend([(6,7,8),(-6,-7,-8)])
    return F

def cycles_case(target=11, seed=631, odd=5):
    """One hub, two joined odd cycles and six choices per vertex.
    A right mark turns cycle B into a path and identifies its endpoints.
    A wrong mark closes B. All four marks are necessary.
    """
    if odd < 5 or odd%2==0:
        raise ValueError("use odd length >= 5")
    F, n = [], 4
    for bit in range(4):
        mark = bit+1 if target>>bit & 1 else -(bit+1)
        V = [tuple(n+6*j+c+1 for c in range(6)) for j in range(2*odd+1)]
        n += 6*len(V)
        for X in V:
            F.append(X)
            F.extend((-a,-b) for a,b in combinations(X,2))
        A,B = V[1:odd+1],V[odd+1:]
        def edge(X,Y,guard=()):
            F.extend(guard+(-a,-b) for a,b in zip(X,Y))
        for X in V[1:]:
            edge(V[0], X)
        for X in A:
            for Y in B:
                edge(X,Y)
        for C in (A,B):
            for X,Y in zip(C,C[1:]):
                edge(X,Y)
        edge(A[-1],A[0])
        edge(B[-1],B[0],(mark,))
        for a,b in zip(B[-1],B[0]):
            F.extend([(-mark,-a,b),(-mark,a,-b)])
    rng = Random(seed)
    perm = list(range(5,n+1))
    rng.shuffle(perm)
    mapping = [0,1,2,3,4]+perm
    rng.shuffle(F)
    return [tuple(mapping[abs(x)] * (1 if x>0 else -1)
                  for x in rng.sample(c,len(c))) for c in F]



def grid(target, paired=False):
    """Force the four-bit target by summing row and column constraints mod 3."""
    if target not in range(16):
        raise ValueError("four-bit target required")
    F = []
    n, block = (4,2) if paired else (6,1)
    for k in range(4):
        base = 5+k*block*n*n
        def cell(i,j):
            x = base + (i*n+j)*block
            return tuple(range(x,x+block))
        for axis in (0,1):
            for i in range(n):
                scope = sum((cell(i,j) if not axis else cell(j,i) for j in range(n)), ())
                marked = axis==0 and i==0
                for bits in product((0,1),repeat=len(scope)):
                    value = sum(all(bits[j:j+block]) for j in range(0,len(bits),block))%3
                    for b in ((0,1) if marked else (None,)):
                        if value != int(marked and b != (target>>k & 1)):
                            guard = (-(k+1) if b else k+1,) if marked else ()
                            F.append(guard+tuple(-x if a else x for x,a in zip(scope,bits)))
    return F


def shield(F):
    """Preserve exactly the first-four-bit mask of ANY list of triples.
    Each occurrence gets a fresh variable. Copies use two XOR equations.
    The padding variables can all be set to true.
    """
    from itertools import count
    fresh = count(5)
    out = []
    def copy(x):
        y,a,b = next(fresh),next(fresh),next(fresh)
        for t in (x,y):
            for i,j in product((0,1), repeat=2):
                out.append((t if i==j else -t, -a if i else a, -b if j else b))
        return y
    hub = {m:copy(m) for m in range(1,5)}
    for clause in F:
        if len(clause)!=3 or any(type(x) is not int or not x for x in clause):
            raise ValueError("use triples of nonzero literals")
        private = []
        for x in clause:
            if abs(x) not in hub:
                hub[abs(x)] = next(fresh)
            v = copy(hub[abs(x)])
            private.append(v if x>0 else -v)
        out.append(tuple(private))
    dummy = [next(fresh) for _ in range(10)]
    for v in range(5,dummy[0]):
        for a,b in zip(dummy[::2],dummy[1::2]):
            out.extend([(v,a,b),(-v,a,b)])
    return out

def force(target):
    return [((m if target>>(m-1)&1 else -m),)*3 for m in range(1,5)]


def selector_triples(formula, prefixes):
    """Compile the batch into a four-bit selector, preserving the live mask."""
    from itertools import count
    from safe_delete import prepare, pins, reduce_cnf, batch
    F,P = prepare(formula, prefixes)
    # The prefix length is at least four. All suffix IDs are already > 4.
    fresh = count(1+max([4]+[abs(x) for c in F for x in c]))
    out = []
    for p,s in zip(P,batch()):
        guard = tuple(-x if b else x for x,b in enumerate(s,1))
        for c in reduce_cnf(F,pins(p)):
            clause = guard+c
            lead = clause[0]
            for x in clause[1:-2]:
                v = next(fresh)
                out.append((lead,x,v))
                lead = -v
            out.append((lead,*clause[-2:]))
    return out

def into_abstention(formula, prefixes):
    return shield(selector_triples(formula,prefixes))
