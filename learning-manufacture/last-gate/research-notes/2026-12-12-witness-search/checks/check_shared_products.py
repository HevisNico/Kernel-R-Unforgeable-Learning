"""Finite checks for the shared-products research note.

Python 3.10+ and the standard library. Run with assertions enabled.
All ranks are exact over the binary field. No asymptotic claim is tested.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, prod, factorial
from random import Random


def basis(items):
    pivots = {}
    for value in items:
        while value:
            i = value.bit_length() - 1
            if i in pivots:
                value ^= pivots[i]
            else:
                pivots[i] = value
                break
    return tuple(pivots.values())


def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def combine(mask, bits):
    value = 0
    for i in indices(mask):
        value ^= bits[i]
    return value


def bitset(values):
    return sum(int(v) << i for i, v in enumerate(values))


def tensors(cols, t, unit):
    for k in range(t + 1):
        for subset in combinations(cols, k):
            out = unit
            for c in subset:
                out &= c
            yield out


def check_group():
    def even(g):
        return sum(a > b for j, a in enumerate(g) for b in g[j+1:]) % 2 == 0

    group = [g for g in permutations(range(5)) if even(g)]
    idx = {g: j for j, g in enumerate(group)}
    mul = [[idx[tuple(a[t] for t in b)] for b in group] for a in group]
    assert len(group) == 60 and idx[tuple(range(5))] == 0

    # Extend a basis of differences by one independent letter difference
    # after a fixed interleaved factor. Work in the full group algebra.
    rng = Random(378)
    for trial in range(4):
        span = [1]
        for j in range(1, 10):
            g = rng.randrange(60) if trial else 0
            new = []
            for v in span:
                moved = [mul[x][g] for x in indices(v)]
                root = sum(1 << x for x in moved)
                for k in range(1, 60):
                    new.append(root ^ sum(1 << mul[x][k] for x in moved))
            span = basis(new)
            assert len(span) == len(basis(v >> 1 for v in span)) == 59
            assert all(v.bit_count() % 2 == 0 for v in span)
    # Negative control over C2, whose augmentation ideal squares to zero.
    nonzero = [v for v in range(1, 4) if v.bit_count() % 2 == 0]
    assert len(basis(nonzero)) == 1
    for u in nonzero:
        for v in nonzero:
            result = 0
            for i in indices(u):
                for j in indices(v):
                    result ^= 1 << ((i+j) % 2)
            assert result == 0
    print("A5: 36 interleaved augmentation ranks for orders 1..9, all 59")


def host_data(rows):
    # A negative label represents a fixed cell. Repeated entries are
    # occurrences of the same unfixed cell at different hidden slots.
    r = len(rows)
    width = len(rows[0])
    names = range(1 << r)
    slots = [Counter(x for i in indices(s) for x in rows[i] if x >= 0)
             for s in names]
    union = [set(c) for c in slots]
    if any(2 * len(union[s]) <= width * s.bit_count() for s in names if s):
        return None
    # The finite tests take the cap to be the entire small hypergraph.
    # This avoids using a random-host asymptotic bound on a toy sample.
    close = []
    for a in names:
        score = [width * s.bit_count() - 2*len(union[s] - union[a]) for s in names]
        best = max(score)
        c = 0
        for s in names:
            if score[s] == best:
                c |= s
        assert score[c] == best and (a & ~c) == 0
        close.append(c)
        for t in names:
            if t and not t & c:
                assert 2*len(union[t]-union[c]) > width*t.bit_count()
    for a, b in product(names, repeat=2):
        if union[b] <= union[close[a]]:
            assert not (close[b] & ~close[a])
    return slots, union, close


def filter_family(rows, data, family, rng):
    slots, union, close = data
    closures = {close[a] for a in family}
    maximal = [k for k in sorted(closures)
               if not any(k != c and not k & ~c for c in closures)]
    k = rng.choice(maximal)
    alive = [a for a in family if close[a] == k]
    chosen = 0
    while True:
        j = 0
        for a in alive:
            j |= a
        moves = [i for i in indices(j & ~chosen)
                 if any(x >= 0 and slots[j][x] == 1 for x in rows[i])]
        if not moves:
            break
        row = rng.choice(moves)
        chosen |= 1 << row
        alive = [a for a in alive if (a >> row) & 1]
        assert alive
    singletons = {x for x, v in slots[j].items() if v == 1}
    assert chosen and singletons
    assert {i for i in indices(j) if set(rows[i]) & singletons} == set(indices(chosen))
    assert {a for a in family if singletons <= union[a]} == set(alive)
    # Stronger check against every possible support, present or absent.
    for b in range(1 << len(rows)):
        if singletons <= union[b]:
            assert not (j & ~close[b])
            assert not (k & ~close[b])
    return len(alive) < len([a for a in family if close[a] == k])


def check_filter():
    rng = Random(29220)
    # Each row of the first cycle has just one private cell.
    cycle = [(j, (j+1) % 4, j+4) for j in range(4)]
    graphs = [cycle, [(0, 0, 1), (2, 1, 3), (3, 4, 5), (5, 6, 7)]]
    for g in graphs:
        assert host_data(g) is not None
    tests = discarded = 0
    for rows in graphs:
        data = host_data(rows)
        for fam_code in range(1, 1 << 15):
            family = [i+1 for i in indices(fam_code)]
            discarded += filter_family(rows, data, family, rng)
            tests += 1
    # Add a sample with fixed cells, repeated cells, and heterogeneous overlaps.
    added = 0
    while added < 90:
        width = rng.choice([3, 5, 9])
        rows = [tuple(rng.randrange(-1, 6*width) for _ in range(width)) for _ in range(6)]
        data = host_data(rows)
        if data is None:
            continue
        added += 1
        for _ in range(45):
            family = rng.sample(range(1, 64), rng.randrange(1, 45))
            discarded += filter_family(rows, data, family, rng)
            tests += 1
    assert discarded > 0
    print(f"Closure: {tests} support families, {discarded} with an internal discard")


def check_ternary_transfer():
    # A 3-cycle of arity-three rows over C3. Test the actual evaluation map
    # including two extra rows on which a fixed input is prescribed.
    rows = [(0, 1, 3), (1, 2, 4), (2, 0, 5), (-1, 3, 6), (-1, 4, 7)]
    assert host_data(rows)
    for pin in range(3):
        assignments = [x+(pin,) for x in product(range(3), repeat=8)]
        out = {tuple(sum(x[i] for i in row) % 3 for row in rows) for x in assignments}
        assert len(out) == 3**5
    # Three coordinates form a core with no singleton in a different
    # toy graph. The public products then obey a relation.
    orders = [(0, 1, 2), (0, 2, 1)]
    assert host_data(orders) is None
    print("C3: full public cubes on three fixed-letter slices and a nonexpanding control")


def check_dimensions():
    rng = Random(99188)
    q, m = 3, 6
    points = list(product(range(q), repeat=m))
    cols = [bitset(x[j] == v for x in points) for j in range(m) for v in range(1, q)]
    unit = (1 << len(points)) - 1
    a = q-1
    trials = 0
    for _ in range(190):
        forms = basis(rng.getrandbits(len(cols)) for _ in range(rng.randrange(5, 16)))
        r = len(forms)
        t = rng.randrange(1, min(4, r//2) + 1)
        funcs = [combine(mask, cols) for mask in forms]
        polys = list(tensors(funcs, t, unit))
        rank = len(basis(polys))
        assert rank * factorial(t) >= prod(r - a*j for j in range(t))
        h = rng.randrange(1, r + 1)
        x0 = rng.randrange(len(points))
        active = unit
        chosen = rng.sample(funcs, h)
        hist = Counter(tuple((v >> j) & 1 for v in chosen) for j in range(len(points)))
        assert max(hist.values())**a * q**h <= (q-1)**h * (q**m)**a
        for f in chosen:
            active &= f if ((f >> x0) & 1) else unit ^ f
        assert active
        restricted = len(basis(f & active for f in polys))
        assert restricted <= sum(comb(r-h, k) for k in range(t+1))
        trials += 1

    # Joint kernel for dense affine conjunctions. The supports live
    # in the real ternary row cube, with no independent-bit substitution.
    all_polys = list(basis(tensors(cols, 2, unit)))
    assert len(all_polys) == 1+m*a+comb(m, 2)*a*a
    kernels = 0
    for _ in range(80):
        union = 0
        for _ in range(5):
            forms = basis(rng.getrandbits(len(cols)) for _ in range(9))
            z = rng.randrange(len(points))
            active = unit
            for f in (combine(x, cols) for x in forms):
                active &= f if ((f >> z) & 1) else unit ^ f
            union |= active
        pivots = {}
        for f in all_polys:
            g = f
            while g & union:
                j = (g & union).bit_length() - 1
                if j not in pivots:
                    pivots[j] = g
                    break
                g ^= pivots[j]
            if not (g & union):
                assert g != 0
                kernels += 1
                break
    assert kernels == 80
    print(f"Affine restrictions: {trials} rank and atom tests and {kernels} nonzero joint multipliers")


def check_symmetric_bound():
    count = 0
    for a in (1, 2, 3, 4):
        q = a+1
        for m in range(1, 7):
            base = [comb(m, j)*a**j for j in range(m+1)]
            for remaining in product(range(a+1), repeat=m):
                h = m*a - sum(remaining)
                coeff = [1] + [0]*m
                for b in remaining:
                    for j in range(m, 0, -1):
                        coeff[j] += b*coeff[j-1]
                for t in range(1, m+1):
                    assert sum(coeff[:t+1]) * (q*m)**t <= sum(base[:t+1]) * (q*m-h)**t
                    count += 1
    print(f"Restriction by row: {count} exact dimension ratio inequalities")




def check_representatives():
    from itertools import combinations_with_replacement
    rng = Random(1137)
    def families():
        # All multisets of three two-column blocks over F_2^3, modulo
        # permutations of the blocks and the columns inside each block.
        types = list(combinations_with_replacement(range(8), 2))
        yield from combinations_with_replacement(types, 3)
        for _ in range(220):
            yield tuple(tuple(rng.randrange(64) for _ in range(2)) for _ in range(5))

    count = mixed = 0
    for blocks in families():
        m = len(blocks)
        all_rows = (1 << m) - 1
        ranks = [len(basis(v for j in indices(mask) for v in blocks[j]))
                 for mask in range(1 << m)]
        R = ranks[-1]
        scores = [R-ranks[all_rows ^ mask] - mask.bit_count() for mask in range(1 << m)]
        B = scores.index(max(scores))
        F = B ^ all_rows
        d = ranks[F]
        assert B.bit_count()+d <= min(m,R)
        assert all(d-ranks[F ^ K] <= K.bit_count()
                   for K in range(1 << m) if K & F == K)
        # Find real representatives directly, without dummy vectors.
        assert any(len(basis(reps)) == d
                   for chosen in combinations(indices(F), d)
                   for reps in product(*(blocks[i] for i in chosen)))
        if B and d:
            mixed += 1
        # Verify the full formal image and its factorization.
        labels = {(tuple(x[j] for j in indices(B)),
                   combine(sum(1 << (2*j+x[j]-1) for j in indices(F) if x[j]),
                           tuple(v for block in blocks for v in block)))
                  for x in product(range(3), repeat=m)}
        assert len(labels) == 3**B.bit_count()*2**d
        count += 1
    assert mixed > 0
    print(f"Affine decomposition: {count} representative and surjection checks, {mixed} mixed cases")


def check_mixed_dimensions():
    from itertools import combinations_with_replacement
    def dims(counts):
        v = [1]+[0]*len(counts)
        for c in counts:
            for j in range(len(counts), 0, -1):
                v[j] += c*v[j-1]
        return [sum(v[:j+1]) for j in range(1,len(counts)+1)]

    tests = 0
    for a in (2,3,4,59):
        allowed = sorted({0,1,2,a//2,a-1,a})
        for m in range(1,7):
            for current in combinations_with_replacement(allowed, m):
                old = dims(current)
                for c in set(current)-{0}:
                    updated = list(current)
                    updated[updated.index(c)] -= 1
                    new = dims(updated)
                    for t,(x,y) in enumerate(zip(old,new),1):
                        assert (x-y)*(a+1)*m >= t*x
                        tests += 1
    print(f"Mixed blocks: {tests} exact one-column deletion inequalities, including q=60")


def check_protected():
    # A product with two ternary and four binary blocks.
    sizes = [3,3,2,2,2,2]
    pts = list(product(*(range(k) for k in sizes)))
    unit = (1 << len(pts))-1
    cols = [bitset(x[j] == v for x in pts) for j,k in enumerate(sizes) for v in range(1,k)]
    polys = basis(tensors(cols, 2, unit))
    rng = Random(192)
    count = 0
    for _ in range(60):
        high = 0
        # The joint kernel is tested on two rank-seven affine conditions.
        for _ in range(2):
            rows = ()
            while len(rows) < 7:
                rows = basis(rng.getrandbits(len(cols)) for _ in range(7))
            anchor = rng.randrange(len(pts))
            good = unit
            for row in rows:
                u = combine(row, cols)
                good &= u if (u >> anchor) & 1 else unit ^ u
            high |= good
        lost = len(basis(p & high for p in polys))
        assert lost*3 < len(polys)
        for v in range(1, 1 << len(cols)):
            w = combine(v, cols)
            assert len(basis(p & w for p in polys))*3 >= len(polys)
            # Strict rank growth on adding W=1 iff some polynomial
            # vanishes on the union of high terms but not on W=1.
            assert len(basis(p & (w | high) for p in polys)) > lost
            count += 1
    print(f"Protection: {count} affine predicates preserved by a joint multiplier")


def check_majority_flags():
    count = 0
    for length in (3, 5, 7, 9):
        upper = bitset(x.bit_count() > length//2 for x in range(1 << length))
        unit = (1 << (1 << length)) - 1
        cols = [bitset(x >> j & 1 for x in range(1 << length)) for j in range(length)]
        polys = list(tensors(cols, length//2, unit))
        for half in (upper, unit ^ upper):
            assert len(basis(p & half for p in polys)) == len(polys)
            count += 1
    # Exhaust all multipliers of degree at most one on four flags and
    # three majority bits. Compute the rank of the flag relation space
    # allowed by eq. (21), with the low-degree right side relaxed to any
    # polynomial of degree at most one.
    n = 7
    unit = (1 << (1 << n)) - 1
    cols = [bitset(x >> j & 1 for x in range(1 << n)) for j in range(n)]
    majority = bitset((x & 7).bit_count() >= 2 for x in range(1 << n))
    low = [unit]+cols
    trials = 0
    for mask in range(1, 1 << (n+1)):
        mult = combine(mask, low)
        relations = []
        for flags in range(16):
            flag = combine(flags, cols[3:])
            left = mult & majority & flag
            if len(basis(low+[left])) == len(low):
                relations.append(flags)
                assert mult & flag == 0
            trials += 1
        assert len(basis(relations)) <= 1
    print(f"Majority: {count} full-rank half-cubes and {trials} multiplier/flag pairs")


def anf_degree(value, n):
    # Binary Moebius transform of a truth table packed as an integer.
    out = value
    for i in range(n):
        low = bitset(not (x & (1 << i)) for x in range(1 << n))
        out ^= (out & low) << (1 << i)
    return max((m.bit_count() for m in indices(out)), default=0)


def check_chronological():
    rng = Random(1843)
    n = 10
    unit = (1 << (1 << n)) - 1
    cols = [bitset(x >> j & 1 for x in range(1 << n)) for j in range(n)]
    pool = list(tensors(cols, 1, unit))

    def coefficient():
        return combine(rng.getrandbits(len(pool)), pool)

    def wire(available):
        z = coefficient()
        for v in available:
            z ^= v & coefficient()
        return z

    trials = 0
    for k in range(4):
        for _ in range(60):
            kept = []
            for j in range(k):
                kept.append(wire(kept) & wire(kept))
            readout = (wire(kept) & wire(kept)) ^ wire(kept)
            assert anf_degree(readout, n) <= 2*(k+1)
            trials += 1
    # A true and a false skipped relation. The only assumed agreement
    # between the modeled gate and its definition is on Q=1 on negatives.
    # A low-weight set with the required evaluation rank forces
    # the same agreement on the full Q=1 cylinder.
    low_half = bitset(x.bit_count() <= 4 for x in range(1 << n))
    assert len(basis(p & low_half for p in tensors(cols, 4, unit))) == sum(comb(n,k) for k in range(5))
    for j in range(n):
        q = unit ^ cols[j]
        y = cols[(j+1) % n]
        z = cols[(j+2) % n]
        p = y & z
        candidates = [p, p ^ cols[j], p ^ y, p ^ unit, p ^ (y & cols[j])]
        for candidate in candidates:
            err = (p ^ candidate) & q
            assert bool(err & low_half) == bool(err)
    print(f"Chronological replay: {trials} degree bounds and 50 cylinder discrepancy tests")



def check_conditioned():
    rng = Random(71391)
    cases = 0
    nontrivial = 0
    graphs = [[(j, (j+1) % 4, j+4) for j in range(4)],
              [(0, 0, 1), (2, 1, 3), (3, 4, 5), (5, 6, 7)]]
    for rows in graphs:
        counts, U, C = host_data(rows)
        full = (1 << len(rows)) - 1
        for F in range(1, full):
            G = C[F]
            avail = [a for a in range(1,full+1) if not a & G]
            for mask in range(1,1 << len(avail)):
                fam = [avail[j] for j in indices(mask)]
                K = max([C[F|a] for a in fam], key=int.bit_count)
                alive = [a for a in fam if C[F|a] == K]
                chosen = 0
                while True:
                    J = 0
                    for a in alive:
                        J |= a
                    S = {v for v,c in counts[J].items() if c == 1} - U[G]
                    moves = [i for i in indices(J & ~chosen) if S.intersection(rows[i])]
                    if not moves:
                        break
                    chosen |= 1 << rng.choice(moves)
                    alive = [a for a in alive if (a & chosen) == chosen]
                assert S and chosen
                assert len(S) >= 2*len(U[J]-U[G])-len(rows[0])*J.bit_count()
                assert {a for a in fam if S <= U[a]} == set(alive)
                for a in avail:
                    if S <= U[a]:
                        assert not (K & ~C[F|a])
                nontrivial += bool(U[J] & U[G])
                cases += 1
    assert nontrivial
    print(f"Conditioned differences: {cases} families, {nontrivial} touching fixed cells")


def check_mixtures():
    rng = Random(88)
    m, d = 7, 3
    full = (1 << m) - 1
    count = high = 0
    for _ in range(150):
        # A core times an arbitrary affine coefficient; each coefficient
        # can see all rows. Use a constant raw term as well.
        terms = [(rng.randrange(1,full+1), rng.randrange(full+1),
                  rng.randrange(full+1), rng.randrange(2)) for _ in range(9)]
        anchor = rng.randrange(1 << m)
        def val(x):
            r = 1
            for core, needed, hits, offset in terms:
                if not ((x^needed) & core):
                    r ^= ((x & hits).bit_count() & 1) ^ offset
            return r
        anf = [val(x ^ anchor) for x in range(1 << m)]
        for i in range(m):
            for x in range(1 << m):
                if x & 1 << i:
                    anf[x] ^= anf[x ^ (1 << i)]
        for switch in range(1 << m):
            y = anchor ^ switch
            if any(not (core & (anchor^needed) & (y^needed))
                   for core, needed, _, _ in terms if core.bit_count() > 4):
                continue
            active = [x for x,v in enumerate(anf) if v and not (x & ~switch)]
            assert sum(anf[x] for x in active) % 2 == val(y)
            for x in active:
                if x.bit_count() >= d:
                    assert any(core.bit_count() <= 4 and
                               (x & ~core).bit_count() <= 1 and not (x & ~(core | hits))
                               for core, _, hits, _ in terms)
                    high += 1
            if not any(x.bit_count() >= d for x in active):
                assert sum(anf[x] for x in active if x.bit_count()<d) % 2 == val(y)
            count += 1
    assert high
    print(f"Anchored mixtures: {count} surviving cubes and {high} high-degree supports")


def check_clamps():
    rng = Random(3772)
    trials = flips = 0
    for _ in range(80):
        m, s = 5, 12
        G = [(rng.randrange(m+i), rng.randrange(m+i), rng.randrange(16))
             for i in range(s)]
        def rule(a, b, table):
            return (table >> (2*a+b)) & 1
        for x in range(1 << m):
            raw = [(x >> j) & 1 for j in range(m)]
            true = raw[:]
            for a,b,table in G:
                true.append(rule(true[a],true[b],table))
            errors = 0
            for target in range(2):
                W = raw + [rng.randrange(2) for _ in range(s-1)] + [target]
                last = true[-1]
                for i,(a,b,table) in enumerate(G):
                    err = W[m+i] ^ rule(W[a],W[b],table)
                    errors += err
                    suffix = W[:m+i+1]
                    for u,v,t in G[i+1:]:
                        suffix.append(rule(suffix[u],suffix[v],t))
                    if last != suffix[-1]:
                        assert err
                        flips += 1
                    last = suffix[-1]
                assert last == target
            assert errors >= 1
            trials += 1
    print(f"Gate substitutions: {trials} paired evaluations and {flips} answer changes")


def check_packing():
    # q=3. Choose k with R * (1/3)**k <= 1/4. Verify the projection
    # law by exact counts on all original assignments via convolution.
    rng = Random(782)
    cases = mixed = residual = 0
    for _ in range(200):
        m = rng.choice((7,8,9))
        r = rng.choice((2,3,4,5))
        blocks = [tuple(rng.randrange(1 << r) for _ in range(2)) for j in range(m)]
        masks = range(1 << m)
        full = (1 << m) - 1
        ranks = [len(basis(v for j in indices(M) for v in blocks[j])) for M in masks]
        R = ranks[-1]
        k = 1
        while 3**k < 4*R:
            k += 1
        B = max(masks, key=lambda M:k*(R-ranks[full ^ M])-M.bit_count())
        F = full ^ B
        d = ranks[F]
        assert B.bit_count()+k*d <= k*R
        assert all(k*(d-ranks[F ^ K])<=K.bit_count() for K in masks if not K & B)
        hist = {0:1}
        for j in indices(F):
            new = Counter()
            for v,num in hist.items():
                for c in (0,)+blocks[j]:
                    new[c ^ v] += num
            hist = new
        assert len(hist) == 1 << d
        assert max(hist.values()) * (1 << d) <= 2*3**F.bit_count()
        residual += bool(d)
        mixed += bool(d and B)
        if d:
            # Independently certify the existence of k disjoint bases.
            good = [M for M in masks if not M & B and M.bit_count()==d and
                    any(len(basis(v))==d for v in product(*(blocks[i] for i in indices(M))))]
            remaining = {F}
            for _ in range(k):
                remaining = {M^J for M in remaining for J in good if J & M == J}
            assert remaining
        cases += 1
    assert mixed and residual
    print(f"Disjoint column bases: {cases} laws, {residual} nonempty residuals, {mixed} mixed cases")


def check_orbits():
    # All subsets of a product of two binary blocks and one ternary block.
    sizes = [3,2,2]
    pts = list(product(*(range(k) for k in sizes)))
    unit = (1 << len(pts))-1
    cols = [bitset(x[j] == v for x in pts) for j,k in enumerate(sizes) for v in range(1,k)]
    count = 0
    for t in (1,2):
        space = basis(tensors(cols,t,unit))
        for A in range(unit+1):
            assert len(basis(v & A for v in space))*len(pts) >= len(space)*A.bit_count()
            count += 1
    print(f"Evaluation orbits: {count} exact subset rank inequalities")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    check_group()
    check_filter()
    check_ternary_transfer()
    check_dimensions()
    check_symmetric_bound()
    check_representatives()
    check_mixed_dimensions()
    check_protected()
    check_majority_flags()
    check_chronological()
    check_conditioned()
    check_mixtures()
    check_clamps()
    check_packing()
    check_orbits()
    print("All finite checks passed.")

