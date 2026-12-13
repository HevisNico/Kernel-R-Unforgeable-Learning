"""Exact checks for joint responses and the critical distribution. Python 3.10+."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial


def require(ok):
    if not ok:
        raise ArithmeticError("certificate failed")


def ceil_div(x, y):
    return -(-x // y)


def taylor(a, d, order):
    """Integer numerator and denominator of T_order(a/d) for 1-exp(-a/d)."""
    num, den = 1, 1
    for k in range(order, 1, -1):
        den *= k*d
        num = den - a*num
    return a*num, d*den


def upper_step(b, lam, scale, q_lo, q_hi, P, Z):
    # All probability bounds are integer multiples of 1/scale.
    # Round A and B up. Use lambda*A^r at the rounded argument.
    r = b-1
    R = scale - (scale-Z)**2 // scale
    R_power = [scale]
    for _ in range(b*b):
        R_power.append(ceil_div(R_power[-1]*R, scale))
    next_P, G, B = [], [], []
    for k in range(1, b+1):
        x = P[k-1]
        A = x + ceil_div((scale-x)*R_power[k], scale)
        B.append(x + ceil_div((scale-q_lo-x)*R_power[k], scale))
        # Evaluate 1-exp(-y) and 1-exp(-y)-q*y, y=lambda*A^r.
        yn = lam.numerator * A**r
        yd = lam.denominator * scale**r
        u, v = taylor(yn, yd, 19)
        next_P.append(min(scale-q_lo, ceil_div(scale*u, v)))
        G.append(ceil_div(scale*u*yd - q_lo*yn*v, v*yd))
    h = [[ceil_div(comb(r,t)*q_hi**t*B[u]**(r-t), scale**(r-1))
          for u in range(b)] for t in range(b)]
    one = sum(R_power[t]*h[t][0]*G[t] for t in range(b))
    two = sum(R_power[t+u+t*u]*h[t][u]*h[u][t]
              for t in range(b) for u in range(b))
    w = lam.numerator*q_hi
    d = lam.denominator
    next_Z = (ceil_div(G[0]**2, scale)
              + ceil_div(2*w*one, d*scale**3)
              + ceil_div(w*w*two, d*d*scale**4))
    next_Z = min(next_Z, ceil_div(next_P[0]**2, scale))
    require(all(0 <= p <= scale-q_lo for p in next_P))
    require(0 <= next_Z <= scale and all(x >= 0 for x in G))
    return next_P, next_Z


def certificate(b, c, lam, digits=14):
    require(2*b*c < lam < F(17,10) < b-1)
    scale = 10**digits
    t0 = taylor(lam.numerator, lam.denominator, 24)
    t1 = taylor(lam.numerator, lam.denominator, 25)
    q_lo = scale - ceil_div(scale*t1[0], t1[1])
    q_hi = scale - scale*t0[0]//t0[1]
    require(0 < q_lo <= q_hi < scale)
    P = [scale-q_lo]*b
    Z = ceil_div(P[0]**2, scale)
    print(f"b={b}, c={c}, lambda={lam}, grid=1/{scale}")
    print(f"  q between {q_lo}/{scale} and {q_hi}/{scale}")
    for j in range(1, 100000):
        P, Z = upper_step(b, lam, scale, q_lo, q_hi, P, Z)
        if j in (100, 1000, 3000) or P[0]*1000 <= scale:
            print(f"  j={j}, P={P}, Z={Z}")
        if P[0]*1000 <= scale:
            return j,P[0],Z
    raise ArithmeticError("no entry in the contracting interval")


def pair_counts(a, limit):
    """Count all and connected loopless pairings by inclusion-exclusion."""
    coeff = [factorial(a)//(factorial(a-2*k)*2**k*factorial(k))
             for k in range(a//2+1)]
    poly, total, connected = [1], [1], [0]

    def matchings(n):
        if n % 2:
            return 0
        count = 1
        for j in range(1, n, 2):
            count *= j
        return count

    for t in range(1, limit+1):
        new = [0]*(len(poly)+len(coeff)-1)
        for i, x in enumerate(poly):
            for j, y in enumerate(coeff):
                new[i+j] += x*y
        poly = new
        total.append(sum((-1)**j*x*matchings(a*t-2*j)
                         for j, x in enumerate(poly)))
        connected.append(total[t]-sum(comb(t-1,s-1)*connected[s]*total[t-s]
                                      for s in range(1,t)))
    return list(zip(total, connected))


def brute_pairings(a, t):
    """Direct enumeration with a partition of the row indices."""
    def visit(slots, parts):
        if not slots:
            return 1, int(len(set(parts)) == 1)
        x = slots[0]
        all_count = conn = 0
        for i, y in enumerate(slots[1:], 1):
            if y != x:
                new = tuple(parts[x] if p == parts[y] else p for p in parts)
                r, s = visit(slots[1:i]+slots[i+1:], new)
                all_count += r
                conn += s
        return all_count, conn

    return visit(tuple(i for i in range(t) for _ in range(a)), tuple(range(t)))


def check_matchings():
    count = 0
    for a in range(1, 5):
        seq = pair_counts(a, 8)
        for t in range(1, min(12//a, 8)+1):
            require(brute_pairings(a, t) == seq[t])
            count += 1
        if a >= 3:
            print(f"a={a}, connected counts for t=2..8: {[c for _,c in seq[2:]]}")
    print(f"Matched direct pairing enumeration on {count} sizes.")


def product_check(biases):
    """Test every polynomial up to complementation using integer point weights."""
    d = len(biases)
    scale = 4096
    weights = []
    for x in range(2**d):
        p = 1
        for i, e in enumerate(biases):
            p *= scale-e if x >> i & 1 else scale+e
        weights.append(p-scale**d)
    require(sum(weights) == 0)
    variables = [sum(1 << x for x in range(2**d) if x >> i & 1)
                 for i in range(d)]
    terms = variables + [x & y for x, y in combinations(variables, 2)]
    best = mask = 0
    for j in range(1, 2**len(terms)):
        # Successive Gray codes differ at the lowest set bit of j.
        mask ^= terms[(j & -j).bit_length()-1]
        best = max(best, abs(sum(w for x, w in enumerate(weights) if mask >> x & 1)))
    x,y,z = [F(v,scale) for v in sorted(biases, reverse=True)[:3]]
    formula = max(x/2, (x+y+x*y)/4, (x+y+z-x*y*z)/4)
    require(F(best, (2*scale)**d) == formula)
    return 2**len(terms)


def check_product():
    cases = [(64,0,0), (64,64,0), (64,64,64), (64,36,28), (32,32,1),
             (64,64,64,64), (1,3,7,9), (61,39,26,6,6), (64,)*5,
             (0,1,1,64,64), (7,55,31,42,19)]
    count = sum(product_check(case) for case in cases)
    print(f"Product formula verified on {count} tests up to complementation "
          f"across {len(cases)} measures.")


def check_ranks():
    # Bound phase differences in units of u, for b >= 3.
    def f(k):
        t = max(k, 4)
        return F(2**(t//2), 2**(3*(t-2)))

    margins = []
    for r in range(4, 24, 2):
        X = sum(comb(r,k)*f(k) for k in range(r+1))
        for linear in (0,1):
            dim = r+1-linear
            A = (5 if r == 4 else 3*r//2) if linear else r+1
            for s in range(4):
                extra = min(s,dim) if s < 3 else dim
                bound = (X-F(linear,16)+F(15,16)*A+extra)/2**(r//2)+F(1,2**14)
                target = (3+s-F(2**s,64**2))/2
                margins.append((target-bound,r,linear,s))
    require(min(margins) == (F(25,16384),6,1,0))
    require(32*177**2 > 1000**2)
    require(64*F(1177,1000)**24 < 2**12)
    require(F(5,12)*F(65,64)**4 < F(444,1000))
    print(f"Ranks 4..22, {len(margins)} comparisons, "
          f"minimum normalized margin: {min(margins)[0]}.")
    print("Geometric tail from rank 24 and product rank bound verified.")


def check_triads():
    """Enumerate equality patterns with at most two product identifications."""
    # With at most two merges only four original edges can participate.
    # Endpoints identified inside an edge are impossible in one host row.
    def partitions(prefix, labels):
        if len(prefix) == 8:
            yield prefix
            return
        i = len(prefix)
        for x in range(labels+1):
            k = max(x+1, labels)
            if i+1-k <= 2 and (i % 2 == 0 or prefix[-1] != x):
                yield from partitions(prefix+(x,), k)

    count = 0
    for p in partitions((), 0):
        d = max(p)+1
        total = sum((-1)**sum(x[i]*x[j] for i,j in zip(p[::2],p[1::2]))
                    for x in product((0,1), repeat=d))
        require(total*16 >= 2**d)
        count += 1
    print(f"Verified the lower bound for {count} product equality patterns.")


def check_group_signs():
    """Enumerate product identifications among three row-disjoint pairs.

    O = ordinary, E = enhanced, S = shifted. Keep three representative
    products in O, the distinguished products and two more in E and S.
    Products omitted from this reduced test contribute factors of 1/2.
    """
    from functools import lru_cache

    @lru_cache(None)
    def average(edges, linear):
        # Remove one component and evaluate its truth table.
        if not edges:
            return F(1)
        nodes = set(edges[0])
        for _ in edges:
            for x, y in edges:
                if x in nodes or y in nodes:
                    nodes.update((x,y))
        rest = tuple(edge for edge in edges if edge[0] not in nodes)
        ids = {x:i for i,x in enumerate(sorted(nodes))}
        block = [(ids[x],ids[y]) for x,y in edges if x in nodes]
        shifts = [ids[x] for x in linear if x in nodes]
        total = sum((-1)**(sum(word[x]*word[y] for x,y in block)
                           +sum(word[x] for x in shifts))
                    for word in product((0,1), repeat=len(ids)))
        return F(total, 2**len(ids))*average(rest, linear)

    def verify(kinds):
        groups, edges, linear, mates = [], [], [], []
        for i,k in enumerate(kinds):
            a = len(groups)
            if k == 'O':
                block = [(0,1), (2,3), (4,5)]
            elif k == 'E':
                block = [(0,1), (0,2), (3,4), (5,6)]
            else:
                block = [(0,1), (2,3), (4,5), (6,7)]
                linear.extend((a,a+2))
                mates.extend((a+1,a+3))
            groups.extend([i]*(1+max(y for x,y in block)))
            edges.extend((x+a,y+a) for x,y in block)
        pair_cap = [sum(kinds[h]=='O' for h in range(3) if h != i)
                    for i in range(3)]
        cap = kinds.count('O')
        base = F(2**kinds.count('E'), 2**len(edges))
        counts = [0,0]

        def visit(labels, classes, remaining):
            if len(labels) == len(groups):
                # Account for the loss budget on each two-group subset.
                if any(sum((7 ^ (1<<i)) & m == (7 ^ (1<<i))
                           for m in classes) > pair_cap[i] for i in range(3)):
                    return
                arcs = tuple((labels[x],labels[y]) for x,y in edges)
                lin = tuple(labels[x] for x in linear)
                value = average(arcs, lin)
                require(value >= 0)
                counts[0] += 1
                if not value:
                    counts[1] += 1
                    seen = set(tuple(sorted(e)) for e in arcs)
                    triangle = any((x,y) in seen and (x,z) in seen and (y,z) in seen
                                   for x,y,z in combinations(range(len(classes)),3))
                    touches = any(classes[labels[y]].bit_count() >= 2 for y in mates)
                    require((kinds == 'OOO' and triangle) or touches)
                else:
                    require(value >= base)
                return
            bit = 1 << groups[len(labels)]
            visit(labels+(len(classes),), classes+(bit,), remaining)
            if remaining:
                for j,mask in enumerate(classes):
                    if mask & bit == 0:
                        visit(labels+(j,), classes[:j]+(mask|bit,)+classes[j+1:],
                              remaining-1)

        visit((), (), cap)
        average.cache_clear()
        return counts

    results = [verify(k) for k in ('OOO','OOE','OOS','OEE','OES','OSS',
                                   'EEE','EES','ESS','SSS')]
    count, zero = map(sum,zip(*results))
    print(f"Checked {count} reduced three-group patterns, {zero} zero means.")


if __name__ == "__main__":
    require(certificate(3, F("0.230371"), F("1.382227"))
            == (7463,11559742174,1330520))
    require(certificate(4, F("0.202850"), F("1.622801"))
            == (3624,2624862,1))
    check_matchings()
    check_product()
    check_ranks()
    check_triads()
    check_group_signs()
