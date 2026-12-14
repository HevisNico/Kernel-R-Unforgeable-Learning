"""Finite checks for the subquadratic range.

Python 3.10+ and the standard library only. A binary polynomial is a set
of monomial masks. A bit in a monomial mask names a free vertex. Pinned
slots are represented by zero in lists of individual slot masks.
"""

from collections import Counter
from itertools import combinations, permutations, product
from random import Random


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def edges(k):
    return list(combinations(range(k),2))


def representatives(k):
    """Graphs on exactly k active vertices, up to simultaneous relabelling."""
    pairs = edges(k)
    reps = set()
    for mask in range(1,1 << len(pairs)):
        g = [e for i,e in enumerate(pairs) if mask >> i & 1]
        if len(set(v for e in g for v in e)) < k:
            continue
        def name(p):
            return tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in g))
        reps.add(min(map(name,permutations(range(k)))))
    return sorted(reps)


def wedge(f,g):
    terms = set()
    for e in f:
        for a in g:
            if not (a & e):
                terms.symmetric_difference_update([a | e])
    return terms


def rank_and_kernel(cols):
    """Return rank and the union of supports of a basis for the kernel."""
    pivots = {}
    support = 0
    for i,source in enumerate(cols):
        col,bits = set(source),1 << i
        while col:
            top = max(col)
            if top not in pivots:
                pivots[top] = col,bits
                break
            v,b = pivots[top]
            col ^= v
            bits ^= b
        if not col:
            support |= bits
    return len(pivots),support


def deficit_sets(rows):
    # The number of free positions used minus (k-2) times the row count.
    union = [0]
    tight = []
    cost = len(rows[0])-2
    for i,row in enumerate(rows):
        bits = sum(row)
        for mask in range(1 << i):
            new = union[mask] | bits
            delta = new.bit_count()-cost*(mask.bit_count()+1)
            if delta < 1:
                return None
            if delta == 1:
                tight.append(mask | 1 << i)
            union.append(new)
    return tight


def check_graph(g,rows,tight,stats):
    forms = [{r[u] | r[v] for u,v in g if r[u] and r[v]} for r in rows]
    if not all(forms):
        # The quartic lemma uses nonlinear rows only.
        return
    rank,_ = rank_and_kernel(forms)
    require(rank == len(rows),(g,rows,"row dependence"))
    pairs = edges(len(rows))
    cols = [wedge(forms[i],forms[j]) for i,j in pairs]
    r,support = rank_and_kernel(cols)
    stats["hosts"] += 1
    stats["columns"] += len(cols)
    stats["kernel dimension"] += len(cols)-r
    for t,(i,j) in enumerate(pairs):
        if not (support >> t & 1):
            continue
        if any(m >> i & m >> j & 1 for m in tight):
            stats["tight"] += 1
            continue
        require(not cols[t],(g,rows,i,j,"unexplained quartic dependence"))
        common = set(rows[i]) & set(rows[j]) - {0}
        centres = set.intersection(*(set(e) for e in g))
        if centres:
            z = min(centres)
            require(rows[i][z] == rows[j][z],(g,rows,"different centres"))
            stats["same centre"] += 1
            continue
        require(len(common) == 2 and 0 not in rows[i]+rows[j],(g,rows,common))
        u,v = common
        # A quadratic form has factor x_u+x_v exactly when the two
        # external neighbourhoods coincide and every edge meets the pair.
        for f in (forms[i],forms[j]):
            require(not wedge(f,{u,v}),(g,rows,f,"missing common factor"))
        stats["two-slot factor"] += 1


def lists(k,n,remaining):
    # Enumerate ordered slot patterns, introducing fresh names in order.
    # Within each row at most one slot may be pinned. Distinct pins do
    # not need separate names in a quadratic part or in the free union.
    old = [1 << i for i in range(n)]
    for p in [-1]+list(range(k)):
        slots = [j for j in range(k) if j != p]
        for q in range(min(n,len(slots),remaining-int(p >= 0))+1):
            for chosen in combinations(slots,q):
                rest = [j for j in slots if j not in chosen]
                row = [0]*k
                for index,j in enumerate(rest,n):
                    row[j] = 1 << index
                for names in permutations(old,q):
                    for j,v in zip(chosen,names):
                        row[j] = v
                    yield tuple(row),n+len(rest)


def exhaustive():
    graphs = representatives(4)
    require(len(graphs) == 7,graphs)
    stats = Counter()
    for x,n in lists(4,0,1):
        for y,m in lists(4,n,n-1):
            if deficit_sets([x,y]) is None:
                continue
            for z,_ in lists(4,m,m-3):
                rows = (x,y,z)
                tight = deficit_sets(rows)
                if tight is not None:
                    stats["patterns"] += 1
                    for g in graphs:
                        check_graph(g,rows,tight,stats)
    print("Three rows on four nonlinear slots, all seven graph types.")
    print(dict(sorted(stats.items())))


def sampled():
    rng = Random(921794)
    bysize = {4:representatives(4),5:representatives(5)}
    stats = Counter()
    for _ in range(18000):
        k = rng.choice((4,4,5))
        g = rng.choice(bysize[k])
        rows,n = [],0
        for i in range(rng.randint(4,8)):
            for attempt in range(30):
                p = int(rng.random() < 0.18)
                q = min(n,rng.choice([1,2,2,2,3])-p)
                refs = [0]*p+[1 << j for j in rng.sample(range(n),q)]
                loc = list(range(n,n+k-len(refs)))
                refs.extend(1 << j for j in loc)
                rng.shuffle(refs)
                tight = deficit_sets(rows+[tuple(refs)])
                if tight is not None:
                    rows.append(tuple(refs))
                    n += len(loc)
                    break
            else:
                break
        if len(rows) >= 4:
            stats["patterns"] += 1
            check_graph(g,rows,deficit_sets(rows),stats)
    print("Sampled configurations with four to eight rows, fixed seed 921794.")
    print(dict(sorted(stats.items())))

def boolean_mul(f,g):
    out = set()
    for a in f:
        for b in g:
            out.symmetric_difference_update([a | b])
    return out


def checks_with_labels():
    # Each tuple specifies the arity, the linear slots and the products.
    # All four predicates have minimum Walsh weight four.
    predicates = [
        (8,range(4,8),[(0,1),(2,3)]),
        (8,range(4,8),[(0,2),(0,3),(1,2),(1,3)]),
        (8,range(4,8),[(0,1),(0,2),(0,3)]),
        (9,range(1,5),[(0,i) for i in range(1,9)])]
    rng = Random(621194)
    stats = Counter()
    for d,linear,quad in predicates:
        for _ in range(700):
            rows,n = [],0
            target = rng.randrange(3,8)
            # Specifying each new row in at most two old positions
            # allows equality patterns with many tight sets.
            for i in range(target):
                for attempt in range(40):
                    p = int(rng.random() < 0.38)
                    q = min(n,rng.choice([1,2,2,2])-p)
                    row = [0]*p+[1 << j for j in rng.sample(range(n),q)]
                    end = n+d-len(row)
                    row.extend(1 << j for j in range(n,end))
                    rng.shuffle(row)
                    tentative = rows+[tuple(row)]
                    tight = deficit_sets(tentative)
                    if tight is not None:
                        rows = tentative
                        n = end
                        break
                else:
                    raise ArithmeticError("failed to sample a regular set")
            outputs = []
            affine = set()
            for i,row in enumerate(rows):
                pin = rng.randrange(2)
                x = [{b} if b else ({0} if pin else set()) for b in row]
                f = set()
                for j in linear:
                    f ^= x[j]
                for j,l in quad:
                    f ^= boolean_mul(x[j],x[l])
                if all(t.bit_count() < 2 for t in f):
                    affine.add(i)
                outputs.append(f)
            pairs = edges(len(rows))
            prods = [boolean_mul(outputs[i],outputs[j]) for i,j in pairs]
            # Every product and every nonlinear output is independent
            # modulo affine seed polynomials.
            basis = prods+[f for i,f in enumerate(outputs) if i not in affine]
            r,_ = rank_and_kernel([{m for m in f if m.bit_count() >= 2}
                                   for f in basis])
            require(r == len(basis),(rows,outputs,"affine collapse"))
            # The kernel modulo degree two is supported on tight pairs
            # and pairs of affine rows.
            _,supp = rank_and_kernel([{m for m in f if m.bit_count() >= 3}
                                      for f in prods])
            for t,(i,j) in enumerate(pairs):
                if supp >> t & 1:
                    in_block = any(m >> i & m >> j & 1 for m in tight)
                    require(in_block or {i,j} <= affine,(rows,outputs,"cubic"))
            stats["hosts"] += 1
            stats["products"] += len(prods)
            stats["affine rows"] += len(affine)
            stats["hosts with tight pairs"] += any(m.bit_count() >= 2 for m in tight)
    print("Cubic terms and independence modulo affine seed forms, fixed seed 621194.")
    print(dict(sorted(stats.items())))



def tri_check(g,rows,tight,stats,full=None,full_rows=None):
    """Test a basis of the quadratic parts, including the affine changes."""
    forms = [{r[u] | r[v] for u,v in g if r[u] and r[v]} for r in rows]
    basis = []
    affine = []
    pivots = {}
    out = None if full is None else list(full)
    for i,source in enumerate(forms):
        col,bits = set(source),1 << i
        while col:
            top = max(col)
            if top not in pivots:
                pivots[top] = col,bits
                basis.append(i)
                break
            v,b = pivots[top]
            col ^= v
            bits ^= b
        if not col:
            require(bits in tight,(rows,g,bits,"circuit"))
            affine.append(i)
            stats["circuits"] += bits.bit_count() > 1
            if out is not None:
                out[i] = set()
                for j,word in enumerate(full):
                    if bits >> j & 1:
                        out[i] ^= word
    pairs = list(combinations(basis,2))
    cols = [wedge(forms[i],forms[j]) for i,j in pairs]
    _,support = rank_and_kernel(cols)
    stats["hosts"] += 1
    stats["columns"] += len(cols)
    stats["supported"] += support.bit_count()
    centres = set.intersection(*(set(e) for e in g))
    for index,(i,j) in enumerate(pairs):
        if not (support >> index & 1):
            continue
        if centres and rows[i][min(centres)] == rows[j][min(centres)]:
            continue
        require(any(set((i,j)) <= set(I) and
                    len({x for t in I for x in rows[t] if x}) <= len(I)+2
                    for sz in range(2,len(basis)+1)
                    for I in combinations(basis,sz)),(rows,g,i,j,"quartic"))
    if out is None:
        return
    labels = [out[i]-{0} for i in affine]
    require(all(len(l)>=4 and all(b.bit_count()==1 for b in l)
                for l in labels),(rows,out,"labels"))
    vertices = set().union(*(set(row) for row in full_rows))-{0}
    ideal = [wedge(l,{v}) for l in labels for v in vertices]
    r = rank_and_kernel(ideal)[0]
    require(rank_and_kernel(ideal+[forms[i] for i in basis])[0]==r+len(basis),
            (full_rows,g,"modulo labels"))
    pairs = edges(len(out))
    products = [boolean_mul(out[i],out[j]) for i,j in pairs]
    _,supp = rank_and_kernel([{m for m in word if m.bit_count()>=3}
                              for word in products])
    require(supp.bit_count()==len(affine)*(len(affine)-1)//2,
            (full_rows,g,out,"cubic kernel"))
    stats["full products"] += len(pairs)
    stats["affine"] += len(affine)


def tri_examples():
    stats = Counter()
    graphs = representatives(3)
    for x,n in lists(3,0,1):
        for y,m in lists(3,n,n):
            if deficit_sets([x,y]) is None:
                continue
            for z,k in lists(3,m,m-1):
                if deficit_sets([x,y,z]) is None:
                    continue
                for w,_ in lists(3,k,k-2):
                    rows = [x,y,z,w]
                    tight = deficit_sets(rows)
                    if tight is not None:
                        for g in graphs:
                            tri_check(g,rows,tight,stats)
    print("Four rows on three active slots, both graph types.")
    print(dict(sorted(stats.items())))


def tri_full():
    rng = Random(134979)
    stats = Counter()
    for g in representatives(3):
        triangle = len(g)==3
        # The balanced core has one linear term for a star and none
        # for a triangle. The biased version reverses these choices.
        for rep in range(3000):
            balanced = bool(rep % 2)
            extras = 3 if balanced else 4
            extra_bit = 1 if triangle else next(i for i in range(3)
                       if not all(i in pair for pair in g))
            linear = list(range(3,3+extras))
            if balanced != triangle:
                linear.append(extra_bit)
            rows = []
            n = 0
            for i in range(rng.randrange(3,9)):
                for _ in range(100):
                    pin = int(rng.random() < 0.27)
                    q = min(n,rng.choice([1,2,2,2,3])-pin)
                    a = [0]*pin+[1 << j for j in rng.sample(range(n),q)]
                    end = n+3+extras-len(a)
                    a += [1 << j for j in range(n,end)]
                    rng.shuffle(a)
                    if i and rng.random()<0.27:
                        a[:3] = rng.choice(rows)[:3]
                        a[3:] = [1 << j for j in range(n,n+extras)]
                        end = n+extras
                    tight = deficit_sets(rows+[a])
                    if tight is not None:
                        rows.append(a)
                        n = end
                        break
                else:
                    raise ArithmeticError("sampling failed")
            full = []
            for row in rows:
                bit = rng.randrange(2)
                x = [{b} if b else ({0} if bit else set()) for b in row]
                f = set()
                for s in linear:
                    f ^= x[s]
                for i,j in g:
                    f ^= boolean_mul(x[i],x[j])
                full.append(f)
            tri_check(g,[row[:3] for row in rows],tight,stats,full,rows)
    print("Three-slot cores with full linear parts, fixed seed 134979.")
    print(dict(sorted(stats.items())))


def boundaries():
    # Two pinned rows with disjoint-product predicate. The two
    # surviving forms share a factor, and their row pair is tight.
    pair = ((1,2,0,4),(1,8,0,16))
    require(3 in deficit_sets(pair) and not wedge({3},{9}),pair)
    # A repeated triangle passes the strict loss test at k=3.
    tri = (1,2,4)
    require(3 in deficit_sets((tri,tri)),tri)
    f = {3,5,6}
    require(rank_and_kernel([f,f]) == (1,3),tri)
    print("Boundary examples: a tight pair after pinning and a repeated triangle.")


if __name__ == "__main__":
    exhaustive()
    sampled()
    checks_with_labels()
    tri_full()
    tri_examples()
    boundaries()
