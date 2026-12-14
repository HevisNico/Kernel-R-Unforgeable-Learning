"""Finite checks for the local stability bounds. Run with Python 3.10+ and assertions."""
from collections import Counter
from itertools import combinations, product
from math import comb, prod
from random import Random

rng = Random(94087)


def masks(n, b):
    return [sum(1 << i for i in t) for t in combinations(range(n), b)]


def derivative(table, h):
    return tuple(a * table[i ^ h] for i, a in enumerate(table))


def diff(table, directions):
    for h in directions:
        table = derivative(table, h)
    return table


def span(directions):
    a = [0]
    for h in directions:
        a += [x ^ h for x in a]
    return a


def box(n, table, sizes):
    """Integer numerator and denominator, merging only equal derivative tables."""
    histogram = Counter({tuple(table): 1})
    den = 1 << n
    for b in sizes:
        step = Counter(x ^ y for x in masks(n, b) for y in masks(n, b))
        assert max(step.values()) == step[0] == comb(n, b)
        den *= comb(n, b)**2
        nxt = Counter()
        for g, count in histogram.items():
            for h, mult in step.items():
                nxt[derivative(g, h)] += count*mult
        histogram = nxt
    assert (sum(histogram.values()) << n) == den
    return sum(c*sum(t) for t, c in histogram.items()), den


def check_box():
    tests = mixtures = 0
    for n in (4, 5, 6):
        N = 1 << n
        for _ in range(10):
            # Real kernels, including zeros, occur before the terminal step.
            g = [rng.choice((-1, -1, 0, 1, 1)) for _ in range(N)]
            def tree(j):
                first, a, b = rng.sample(range(n), 3)
                return [int((x >> (a if (x >> first) & 1 else b)) & 1) ^ j
                        for x in range(N)]
            f, h = tree(0), tree(1)
            for d, e, selector in ((2, 4, f), (4, 64, [x*y for x,y in zip(f,h)])):
                b = rng.choice((1, 2))
                m = n-2
                P, Q = comb(m,b), comb(n,b)
                num, den = box(n, g, [b]*d)
                lhs = sum(x*y for x, y in zip(g, selector))
                assert abs(lhs)**(1 << d)*P**e*den <= N**(1 << d)*Q**e*num
                tests += 1
            sign = [rng.choice((-1, 1)) for _ in range(N)]
            for sizes in ((1, 2), (1, 2, 2, 1), (2, 2, 1, 1, 1, 2)):
                num, den = box(n, sign, sizes)
                assert all(num*comb(n,b) >= den for b in sizes)
                mixtures += 1
    print(f"Moment inequalities: {tests} real kernels and tree products.")
    print(f"Collision floor: {mixtures} sign kernels with unequal mask sizes.")


def block(i, entry, x, n):
    """Two probes and an input-dependent second address, with one state bit."""
    u = (2*i+entry) % n
    first = (x >> u) & 1
    v = (u+1+first) % n
    second = (x >> v) & 1
    mask = (1 << u) | (1 << v)
    return entry ^ first ^ second, mask, mask & x


def flag_label(i, path, states):
    # The label and flag may use even the proposed final state.
    _, mask, data = path
    flag = (data.bit_count() + i + states[-1]) % 3 == 0
    return flag, (-1 if flag else mask ^ states[-1])


def test_paths():
    n, r = 6, 3
    words = range(1 << n)
    checks = tested = good = 0
    for i, entry in product(range(r), range(2)):
        by_path = {}
        for x in words:
            by_path.setdefault(block(i,entry,x,n), []).append(x)
        for (_, m, v), xs in by_path.items():
            assert xs == [x for x in words if x & m == v]
            for (_, m2, v2), ys in by_path.items():
                collision = ((v ^ v2) & m & m2).bit_count()
                assert min((x ^ y).bit_count() for x in xs for y in ys) == collision
                checks += 1
    def real_record(x):
        paths, states = [], [0]
        for j in range(r):
            paths.append(block(j, states[-1], x, n))
            states.append(paths[-1][0])
        return tuple(states), tuple(flag_label(j,p,states) for j,p in enumerate(paths))
    true = [real_record(x) for x in words]
    # For the entropy check use two coarse blocks, of four and two probes.
    # Condition on all coarse boundary states and the sampled block index.
    # A one-bit label names either of the two most frequent sets.
    contexts = {}
    for x, (states, _) in enumerate(true):
        for i, subblocks in enumerate(((0, 1), (2,))):
            key = ((states[0], states[2], states[3]), i)
            support = 0
            for j in subblocks:
                support |= block(j, states[j], x, n)[1]
            contexts.setdefault(key, Counter())[support] += 1
    assert any(len(counts) > 2 for counts in contexts.values())
    for frequencies in contexts.values():
        total = sum(frequencies.values())
        tail = sum(sorted(frequencies.values(), reverse=True)[2:])
        # H(B | Z=z) >= P[unlisted | Z=z] after exponentiation.
        assert total**total >= (1 << tail) * prod(k**k for k in frequencies.values())
    # Include proposals assembled from mutually inconsistent block paths.
    proposals = []
    for exits in product((0,1), repeat=r):
        states = (0,) + exits
        all_tags = []
        for j in range(r):
            possible = {block(j,states[j],x,n) for x in words}
            all_tags.append({flag_label(j,p,states) for p in possible if p[0]==states[j+1]})
        proposals.extend((states,tags) for tags in product(*all_tags))
    for sample in product(range(4),repeat=r):
        def groups(tags):
            return [(c & 1) if tag[0] else (2+(c >> 1))
                    for c,tag in zip(sample,tags)]
        def direct(x):
            states,tags = true[x]
            read = [0]*4
            for j,g in enumerate(groups(tags)):
                read[g] |= block(j,states[j],x,n)[1]
            return all(N.bit_count()<=3 for N in read)
        for rec in proposals:
            states, tags = rec
            assignment = groups(tags)
            def verifier(x, group):
                read = 0
                for j, g in enumerate(assignment):
                    if g == group:
                        P = block(j, states[j], x, n)
                        if P[0] != states[j+1] or flag_label(j,P,states) != tags[j]:
                            return False
                        read |= P[1]
                return read.bit_count() <= 3
            for x in words:
                observed = all(verifier(x,g) for g in range(4))
                assert observed == (rec == true[x] and direct(x))
                tested += 1
                good += observed
    assert 0 < good < tested
    print(f"Leaf distance: {checks} ordered pairs. Record checks: {tested}, accepted {good}.")
    print(f"Conditional set entropy: {len(contexts)} boundary and block contexts.")


def check_selectors():
    # The first graph has no bad edge at radius H and threshold H*L.
    # In the second graph every distinct selector pairing gives a bad edge
    # when the prescribed exits coincide.
    for w in (3, 5, 7):
        L = 3
        def addresses(s):
            m = (1 << w)-1
            for i in range(w):
                j = 2*i+((s >> i) & 1)
                m |= ((1 << L)-1) << (w+L*j)
            return m
        pairs = 0
        for s, t in combinations(range(1 << w), 2):
            A, B = addresses(s), addresses(t)
            c = (s ^ t).bit_count()
            assert (A & ~B).bit_count() == (B & ~A).bit_count() == c*L
            if c <= 2:
                assert (A & ~B).bit_count() <= 2*L
            assert c <= w and (A & ~B).bit_count() > L-1
            pairs += 1
        for r in range(10):
            payload = rng.getrandbits(w+2*L*w) & ~((1 << w)-1)
            ctx = {}
            for s in range(1 << w):
                end = (payload & addresses(s)).bit_count() & 1
                boundary = (end, end ^ (r & 1))
                ctx.setdefault((boundary, rng.randrange(2)), []).append(s)
            # Every pair in a cell violates the rule with H=w and h=L-1.
            # Hence at most one string per cell can remain nonexceptional.
            assert len(ctx) <= 4
            for strings in ctx.values():
                for s, t in combinations(strings, 2):
                    assert (s ^ t).bit_count() <= w
                    assert (addresses(s) & ~addresses(t)).bit_count() > L-1
        print(f"Selector paths: {w} selectors, {pairs} distinct pairs, 10 payloads.")


def group_checks():
    # A toy block reads a selector, a corresponding address, then a tag bit.
    # After holding a boundary outcome fixed, verify the support bound on all
    # translated copies around a point. This uses the logic, not the asymptotic
    # scale, of the staged estimate.
    n = 8
    groups = []
    for x in range(1 << n):
        support = 1 | (1 << (1 + (x&1))) | (1 << 3)
        tag = (x >> 3) & 1
        groups.append((support, tag))
    count = mixed = 0
    indicator = [1 - tag for _, tag in groups]
    for a, b in combinations(masks(n, 1), 2):
        joint = diff(indicator, (a, b))
        for x in range(1 << n):
            cube = [x^v for v in span([a,b])]
            records = [groups[y] for y in cube]
            assert joint[x] == int(all(tag == 0 for _, tag in records))
            if len({tag for _,tag in records}) != 1:
                continue
            sets = [m for m,_ in records]
            union = 0
            for m in sets:
                union |= m
            assert all((m & ~sets[0]).bit_count() <= 1 for m in sets)
            assert n-union.bit_count() >= n-sets[0].bit_count()-(len(cube)-1)
            assert n-union.bit_count() >= 4
            count += 1
            mixed += len(set(sets)) > 1
    assert 0 < mixed < count
    # Radius-one approximation lists are a special case of the h=2 rule.
    predictions = [0b1011, 0b1100]
    clusters = [[m for m in range(1<<n) if (m ^ center).bit_count() <= 1]
                for center in predictions]
    for cluster in clusters:
        assert all((x^y).bit_count() <= 2 for x,y in product(cluster,repeat=2))
    print(f"Common unread sets: {count} matched cubes, {mixed} with changing addresses.")


def arithmetic_checks():
    n = 9
    N = 1 << n
    def mul(x, y):
        p = 0
        while y:
            if y&1:
                p ^= x
            x <<= 1
            if x&N:
                x ^= 0x211
            y >>= 1
        return p
    def inv(x):
        a = 1
        for _ in range(N-2):
            a = mul(a,x)
        assert mul(x,a) == int(x != 0)
        return a
    def trace(x):
        t = 0
        for _ in range(n):
            t ^= x
            x = mul(x,x)
        assert t in (0,1)
        return t
    table = [1-2*trace(inv(x)) for x in range(N)]
    cube_count = 0
    for d in (2,4,6):
        for i in range(48):
            while True:
                vs = [rng.randrange(N) for _ in range(d)]
                V = set(span(vs))
                if len(V) == 1 << d:
                    break
            C = diff(table, vs)
            off = sum(s for x,s in enumerate(C) if x not in V)
            assert off**2 <= (2*len(V)-1)**2*N
            A = rng.randrange(N)
            while A.bit_count()>d:
                A &= A-1
            twist = [1-2*int(x&A==A) for x in range(N)]
            assert len(set(diff(twist,vs))) == 1
            assert abs(sum(diff([a*b for a,b in zip(table,twist)],vs))) == abs(sum(C))
            assert diff(diff(table,vs[:2]), vs[2:]) == C
            assert diff(table,vs+[rng.choice(tuple(V))]) == (1,)*N
            cube_count += 1
    print(f"Binary field of order {N}: {cube_count} independent cubes and dependent extensions.")


def budgets():
    checks = 0
    for q in (20, 21, 33, 80, 128, 512):
        for S in (1, 64*q, 1 << (5*q)):
            n = S << (40*q)
            H = S << (12*q)
            R = 1 << (6*q)
            a = S << q
            h = n >> (10*q+8)
            m = n >> (2*q+2)
            b = [S << (8*q+4*i) for i in range(q+1)]
            assert (1 << (17*q))*H <= h
            assert (1 << (2*q+2))*R*h <= m
            assert R*(S+a+3) < q*b[0]//2
            assert b[-1] == H
            assert 8*b[0]+4*sum(b[1:]) < 5*H
            assert 2*b[-1] <= m
            assert n//3 >= 32*q*b[-1]
            assert (4*q+192)*b[0]+4-32*q*b[0] <= -16*q*b[0]
            diameter = 8*b[0]
            for i in range(1,q+1):
                assert diameter < b[i]
                diameter += 4*b[i]
                assert (8*q+16)*b[i]+2*q+5-28*q*b[i] <= -8*q*b[i]
            checks += 1
        S = 64*q
        n = S << (40*q)
        w = 4*(S << q)
        B = n*q*q//R
        length = B//w-q
        assert B == w*(length+q)
        assert length > n >> (10*q+8)
        assert q*w <= S << (12*q)
        assert (B << q)+R*w*q < n
    print(f"Integer parameter tests: {checks} budgets and 6 selector constructions.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are enabled.")
    check_box()
    test_paths()
    check_selectors()
    group_checks()
    arithmetic_checks()
    budgets()
    print("All finite checks passed.")
