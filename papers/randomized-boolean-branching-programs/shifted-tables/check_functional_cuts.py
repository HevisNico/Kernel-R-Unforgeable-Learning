"""Finite checks for Which inputs can a circuit keep private?

Python 3.10+, no third-party packages. Bit i denotes coordinate i.
Polynomials are sets of square-free monomials, encoded by bit masks.
Use search(n, updates, out, groups, h) for a supplied disjoint family,
or discover(n, updates, out, k) for the constant-size group search.
A returned word is checked on the given program. None decides the
empty case only under the promise. Tests run with assertions enabled.
"""

from itertools import combinations, product
from math import comb
from random import Random


def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b


def parity(x):
    return x.bit_count() & 1


def combine(m, columns):
    v = 0
    for b in bits(m):
        v ^= columns[b.bit_length()-1]
    return v


def add(basis, x, tag=0):
    """Echelon dictionary with optional attached witnesses."""
    while x:
        b = x & -x
        if b not in basis:
            basis[b] = (x, tag)
            return True, tag
        y, t = basis[b]
        x ^= y
        tag ^= t
    return False, tag


def independent(rows):
    basis = {}
    return [x for x in rows if add(basis, x)[0]]


def solve(mask, eqs):
    """Particular point and basis of the homogeneous solution space."""
    basis = {}
    for row, rhs in eqs:
        ok, v = add(basis, row & mask, rhs)
        if not ok and v:
            return None

    def lift(x, affine):
        for b in sorted(basis, reverse=True):
            row, rhs = basis[b]
            x ^= b * (parity(row & x) ^ (affine & rhs))
        return x

    return lift(0, 1), [lift(b, 0) for b in bits(mask ^ sum(basis))]


def value(q, x):
    return sum((m & x) == m for m in q) & 1


def mul(a, b):
    q = set()
    for u, v in product(a, b):
        q ^= {u | v}
    return q


def linear(row, bias=0):
    return set(bits(row)) | ({0} if bias else set())


def substitute(q, forms):
    p = set()
    for m in q:
        term = {0}
        for b in bits(m):
            term = mul(term, forms[b])
        p ^= term
    return p


def walsh(mask, p):
    """Unnormalized sum of signs on all live variables."""
    scale = 1
    while True:
        m = next((t for t in p if t.bit_count() == 2), 0)
        if not m:
            sign = -1 if 0 in p else 1
            return 0 if p - {0} else (scale * sign) << mask.bit_count()
        a, b = bits(m)
        left = {t ^ a for t in p if t & a and t != m}
        right = {t ^ b for t in p if t & b and t != m}
        p = {t for t in p if not t & m} ^ mul(left, right)
        mask ^= m
        scale *= 2


def split_equations(eqs, polys):
    """Row reduce homogeneous quadratic parts, moving affine rows to eqs."""
    pivots, affine = {}, list(eqs)
    for p in polys:
        while True:
            m = max((t for t in p if t.bit_count() == 2), default=0)
            if not m:
                affine.append((sum(p), int(0 in p)))
                break
            if m not in pivots:
                pivots[m] = p
                break
            p = p ^ pivots[m]
    return affine, list(pivots.values())


def count(mask, eqs, polys):
    eqs, polys = split_equations(eqs, polys)
    sol = solve(mask, eqs)
    if sol is None:
        return 0
    x, vs = sol
    forms = {b: linear(sum(1 << i for i, v in enumerate(vs) if b & v),
                       int(bool(x & b))) for b in bits(mask)}
    qs = [substitute(p, forms) for p in polys]
    total = 0
    for sel in range(1 << len(qs)):
        q = set()
        for b in bits(sel):
            q ^= qs[b.bit_length()-1]
        total += walsh((1 << len(vs))-1, q)
    assert total >= 0 and not total % (1 << len(qs))
    return total >> len(qs)


def periods(mask, polys):
    """Common translation periods supported on mask. Other variables vary."""
    rows = []
    for q in polys:
        polar = {}
        for m in q:
            if m.bit_count() == 2:
                for a in bits(m):
                    polar[a] = polar.get(a, 0) ^ (m ^ a)
        rows.extend((x, 0) for x in polar.values())
    vs = solve(mask, rows)[1]
    for q in polys:
        good, bad = [], []
        for v in vs:
            (bad if value(q, v) ^ value(q, 0) else good).append(v)
        vs = good + [u ^ bad[0] for u in bad[1:]]
    return vs


def profile(n, updates, out, group):
    raw = (1 << n)-1
    z = sum(1 << (n+i) for i in group)
    qs = [q for i, q in enumerate(updates) if i not in group] + [out]
    p = periods(raw | z, qs)
    u = independent(v & raw for v in p)
    return u, len(group) - (len(p)-len(u))


def allocate(n, profiles):
    """Give each basis direction to one source. Last source has no updates."""
    ts = [[] for _ in range(len(profiles)+1)]
    basis = {}
    for i, (vs, _) in enumerate(profiles):
        for v in vs:
            if add(basis, v)[0]:
                ts[i].append(v)
    gain = len(basis) - sum(c for _, c in profiles)
    for v in bits((1 << n)-1):
        if add(basis, v)[0]:
            ts[-1].append(v)
    return ts, gain


def discover(n, updates, out, k):
    candidates = {frozenset(a): profile(n, updates, out, a)
                  for d in range(1, k+1)
                  for a in combinations(range(len(updates)), d)}
    picked, span = [], []
    while candidates:
        def marginal(a):
            vs, cost = candidates[a]
            return len(independent(span + vs)) - len(span) - cost
        group = max(candidates, key=marginal)
        if marginal(group) <= 0:
            break
        picked.append(group)
        span = independent(span + candidates[group][0])
        candidates = {a: v for a, v in candidates.items() if not a & group}
    return picked


def evaluate(n, updates, out, x):
    for i, q in enumerate(updates):
        x |= value(q, x) << (n+i)
    return value(out, x)


def transcript(n, updates, out, groups):
    """Compile the linear questions and change raw basis once."""
    profiles = [profile(n, updates, out, a) for a in groups]
    if not profiles:
        return transcript(n, updates, out, [()])
    ts, gain = allocate(n, profiles)
    columns = sum(ts, [])
    forms = {1 << j: linear(sum(1 << i for i, v in enumerate(columns)
                               if v & (1 << j))) for j in range(n)}
    owner = {}
    masks = []
    offset = 0
    for j, (vs, a) in enumerate(zip(ts, list(groups)+[()])):
        mask = ((1 << len(vs))-1) << offset
        offset += len(vs)
        for i in a:
            assert i not in owner
            owner[i] = j
            mask |= 1 << (n+i)
        masks.append(mask)

    bases = [{} for _ in masks]
    plan = []
    for i, q in enumerate(list(updates) + [out]):
        p = substitute(q, forms)
        dest = owner.get(i)
        queries = []
        for j, mask in enumerate(masks):
            if j == dest:
                continue
            per = periods(mask, [p])
            need = solve(mask, [(v, 0) for v in per])[1]
            for row in need:
                assert row < 1 << (n+i)
                if add(bases[j], row)[0]:
                    queries.append((j, row))
        plan.append((dest, p, queries))
        b = 1 << (n+i)
        forms[b] = {b}
    assert gain == n - sum(len(qs) for _, _, qs in plan)
    return columns, masks, gain, plan


def score_sum(masks, eqs, polys, score):
    """Sum a sparse sign expansion over the Cartesian product at a leaf."""
    total = 0
    for row, weight in score.items():
        term = weight
        for mask, constraints, qs in zip(masks, eqs, polys):
            local = mask & row
            term *= (count(mask, constraints+[(local, 0)], qs)
                     - count(mask, constraints+[(local, 1)], qs))
        total += term
    return total


def weight_guard(rows, threshold, offset=0):
    """Twice (weight - threshold + 1) and a deficit for the unscaled score.

    The rows must define an invertible square map. The optional constant
    offset is a word in the image coordinates.
    """
    n = len(rows)
    assert len(independent(rows)) == n and all(0 < r < 1 << n for r in rows)
    score = {0: n-2*(threshold-1)}
    for j, r in enumerate(rows):
        score[r] = 1 if offset >> j & 1 else -1
    deficit = sum((threshold-j)*comb(n, j) for j in range(threshold))
    return score, deficit


def search(n, updates, out, groups, h, score=None, deficit=0):
    """Return a witness, final coverage and the saving of the given allocation.

    With a guard, out is the unguarded program's output. Supply a sparse
    sign expansion (any positive scaling) and a certified deficit bound
    for an integer score in the original raw coordinates. The promise
    must hold for the conjunction with the strict positive-score test.
    """
    target = ((1 << h)+deficit).bit_length()
    assert 0 <= h < n and target <= n
    cols, masks, gain, plan = transcript(n, updates, out, groups)
    if score is not None:
        score = {sum(parity(v & row) << i for i, v in enumerate(cols)): weight
                 for row, weight in score.items()}
    branching = max(0, target - gain)
    # A state holds the public core bits and each source's equations.
    states = [(0, [[] for _ in masks], [[] for _ in masks])]
    witness, coverage = None, 0
    for i, (dest, p, queries) in enumerate(plan):
        for j, row in queries:
            children = []
            for core, eqs, polys in states:
                sizes = [count(masks[j], eqs[j]+[(row, b)], polys[j])
                         for b in (0, 1)]
                for b in ((0, 1) if branching > 0 else (int(sizes[1] > sizes[0]),)):
                    if sizes[b]:
                        new = eqs.copy()
                        new[j] = eqs[j]+[(row, b)]
                        children.append((core, new, polys))
            states = children
            branching -= 1
        updated = []
        for core, eqs, polys in states:
            # Representatives need only match linear answers, not updates.
            v = core
            for j, mask in enumerate(masks):
                if j != dest:
                    v |= solve(mask, eqs[j])[0]
            if dest is not None:
                forms = {b: ({b} if b & masks[dest] else {0} if b & v else set())
                         for b in bits((1 << (n+i))-1)}
                new = polys.copy()
                new[dest] = polys[dest]+[substitute(p, forms) ^ {1 << (n+i)}]
                updated.append((core, eqs, new))
            elif i < len(updates):
                updated.append((core | (value(p, v) << (n+i)), eqs, polys))
            else:
                size = 1
                for j, mask in enumerate(masks):
                    size *= count(mask, eqs[j], polys[j])
                coverage += size
                if witness is None and value(p, v):
                    if score is not None and score_sum(masks, eqs, polys, score) <= 0:
                        continue
                    x = 0
                    fixed = [rows.copy() for rows in eqs]
                    for j, mask in enumerate(masks):
                        for b in bits(mask & ((1 << n)-1)):
                            fixed[j].append((b, 0))
                            if score is None:
                                mass = count(mask, fixed[j], polys[j])
                            else:
                                mass = score_sum(masks, fixed, polys, score)
                            bit = int(mass <= 0)
                            fixed[j][-1] = (b, bit)
                            x |= b*bit
                    if score is not None:
                        assert sum(w*(-1)**parity(x & r) for r, w in score.items()) > 0
                    witness = combine(x, cols)
                    assert evaluate(n, updates, out, witness)
        states = updated
    assert (1 << max(gain, target)) <= coverage <= (1 << n)
    return witness, coverage, gain


def normalize(n, ports):
    """Rows are pairs (mask on x then products, constant)."""
    s = len(ports)//2
    assert len(ports) == 2*s+1
    cols = [sum(1 << i for i, (r, _) in enumerate(ports) if r >> j & 1)
            for j in range(n+s)]
    basis, pivots, tags = {}, [], [0]*s
    for j in range(n):
        add(basis, cols[j], 1 << j)
    for i in reversed(range(s)):
        ok, t = add(basis, cols[n+i], 1 << (n+i))
        if ok:
            pivots.append(i)
            tags[i] = 1 << (n+i)
        else:
            tags[i] = t ^ (1 << (n+i))
    pivots.reverse()
    shifts = [t & ((1 << n)-1) for t in tags]
    for i, sh in enumerate(shifts):
        assert not any(parity(r & sh) for r, _ in ports[:2*i+2])

    def form(port):
        r, c = port
        row = (r & ((1 << n)-1)) | sum(1 << (n+k) for k, j in enumerate(pivots)
                                      if r & (1 << (n+j)))
        return linear(row, c)

    ys = [mul(form(ports[2*i]), form(ports[2*i+1])) for i in range(s)]
    updates = []
    for k, j in enumerate(pivots):
        q = set()
        for i, t in enumerate(tags):
            if t >> (n+j) & 1:
                assert i <= j
                q ^= ys[i]
        assert all(m < 1 << (n+k) for m in q)
        updates.append(q)
    return updates, form(ports[-1]), shifts, ys


def read_ports(n, ports, x):
    for i in range(len(ports)//2):
        a, b = [parity(r & x) ^ c for r, c in ports[2*i:2*i+2]]
        x |= (a & b) << (n+i)
    r, c = ports[-1]
    return x >> n, parity(r & x) ^ c


def test_normalization(rng):
    runs = words = nontrivial = 0
    for n, s in product(range(1, 6), range(1, 7)):
        for _ in range(60):
            ports = [(rng.randrange(1 << (n+i//2)), rng.randrange(2))
                     for i in range(2*s+1)]
            updates, out, shifts, ys = normalize(n, ports)
            rows = [r for r, _ in ports]
            assert len(updates) == (len(independent(rows))
                                    - len(independent(r & ((1 << n)-1) for r in rows)))
            seen = set()
            ones = 0
            for x in range(1 << n):
                y, result = read_ports(n, ports, x)
                u = x ^ combine(y, shifts)
                seen.add(u)
                v = u
                for i, q in enumerate(updates):
                    v |= value(q, v) << (n+i)
                assert y == sum(value(q, v) << i for i, q in enumerate(ys))
                assert result == value(out, v)
                ones += result
                words += 1
            assert len(seen) == 1 << n
            assert ones == 1 << n or ((1 << n)-ones) << (len(updates)+1) >= 1 << n
            nontrivial += int(any(shifts))
            runs += 1
    print("Port systems, nonzero shifts, input words:", runs, nontrivial, words)


def randq(rng, n, degree=2):
    return {sum(t) for d in range(degree+1) for t in combinations(
        list(bits((1 << n)-1)), d) if rng.randrange(3) == 0}


def test_local(rng):
    tests = 0
    for n in range(1, 8):
        for j in range(120):
            polys = [randq(rng, n) for _ in range(j % 4)]
            mask = rng.randrange(1 << n)
            eqs = [(rng.randrange(1 << n), rng.randrange(2)) for _ in range(j % 5)]
            mask_all = (1 << n)-1
            assert count(mask_all, eqs, polys) == sum(
                all(parity(x & r) == c for r, c in eqs)
                and not any(value(q, x) for q in polys) for x in range(1 << n))
            vs = periods(mask, polys)
            exact = {v for v in range(1 << n) if not v & ~mask and all(
                value(q, x ^ v) == value(q, x)
                for q in polys for x in range(1 << n))}
            assert {combine(i, vs) for i in range(1 << len(vs))} == exact
            tests += 1
    print("Counts and common period spaces vs. enumeration:", tests)


def packings(left, k):
    if not left:
        yield []
        return
    first, rest = left[0], left[1:]
    yield from packings(rest, k)
    for d in range(k):
        for others in combinations(rest, d):
            for tail in packings([v for v in rest if v not in others], k):
                yield [(first,)+others]+tail


def test_packing(rng):
    pack_count = basis_count = cases = 0
    n, s = 3, 5
    bases = [cols for cols in combinations(range(1, 1 << n), n)
             if len(independent(cols)) == n]
    for j in range(36):
        qs = [randq(rng, n+i) for i in range(s)]
        out = randq(rng, n+s, 1)
        if j % 3 == 0:
            qs = [{3}, {6}, {4, 8}, {8 | 16}, {16 | 32}]
        for k in (1, 2, 3):
            prof = {a: profile(n, qs, out, a) for d in range(k+1)
                    for a in combinations(range(s), d)}
            best = 0
            for groups in packings(list(range(s)), k):
                _, gain = allocate(n, [prof[a] for a in groups or [()]])
                best = max(best, gain)
                pack_count += 1
            found = discover(n, qs, out, k)
            score = transcript(n, qs, out, found)[2]
            assert score <= best <= (2*k+1)*score
            cases += 1
        # Direct optimization for two specified sources. Independent
        # assignment of each basis vector includes every direct sum.
        groups = [(0, 3), (1, 4)]
        _, predicted = allocate(n, [prof[a] for a in groups])
        actual = -2*s
        for cols in bases:
            forms = {1 << i: linear(sum(1 << j for j, v in enumerate(cols)
                                         if v >> i & 1)) for i in range(n)}
            forms.update({1 << i: {1 << i} for i in range(n, n+s)})
            transformed = [substitute(q, forms) for q in qs+[out]]
            for pick in range(1 << n):
                gain = 0
                for a, raw in zip(groups, (pick, pick ^ ((1 << n)-1))):
                    z = sum(1 << (n+i) for i in a)
                    ps = periods(raw | z, [p for i, p in enumerate(transformed)
                                           if i not in a])
                    gain += len(ps)-len(a)
                actual = max(actual, gain)
                basis_count += 1
        assert predicted == actual
    print("Basis allocations, disjoint families, greedy comparisons:",
          basis_count, pack_count, cases)


def test_search(rng):
    cases = empty = dense = mixed = 0
    for n in range(1, 7):
        s = 5
        for j in range(40):
            qs = [randq(rng, n+i) for i in range(s)]
            out = randq(rng, n+s, 1)
            if j % 5 == 0:
                out = {0} if j % 10 else set()
            if n >= 3 and j % 4 == 1:
                qs = [{1, 2, 3}, {4, 1 << n}, {4 | (1 << (n+1))},
                      {(1 << n) | (1 << (n+2))}, {1 << (n+3)}]
                out = {1 << (n+4)}
            ones = sum(evaluate(n, qs, out, x) for x in range(1 << n))
            for groups in ([(0, 2), (1, 3)], discover(n, qs, out, 2), []):
                for h in range(n):
                    x, covered, _ = search(n, qs, out, groups, h)
                    if x is None:
                        assert covered <= (1 << n)-ones
                    if not ones:
                        assert x is None
                        empty += 1
                    elif (1 << n)-ones <= 1 << h:
                        assert x is not None
                        dense += 1
                    else:
                        mixed += 1
                    cases += 1
    print("Searches, empty, few zeros, outside promise:", cases, empty, dense, mixed)


def test_families():
    # The OR of two inputs as a product update followed by a linear form.
    # H here is the AND of these forms. Exact coverage holds even when
    # the number of zeros falls outside the promise.
    for m in range(2, 13):
        n = 2*m
        qs = [{3 << (2*i)} for i in range(m)]
        flags = [linear((3 << (2*i)) | (1 << (n+i))) for i in range(m)]
        acc = flags[0]
        for flag in flags[1:]:
            qs.append(mul(acc, flag))
            acc = {1 << (n+len(qs)-1)}
        groups = [(i,) for i in range(m)]
        x, coverage, gain = search(n, qs, acc, groups, m-1)
        assert x is not None and coverage == 3**m and gain == m
    # Repeated quadratic parts leave a single equation and affine rows.
    p = {3, 5, 6}
    rows = [p ^ {1 << (i+3)} for i in range(80)]
    assert len(split_equations([], rows)[1]) == 1
    assert count((1 << 83)-1, [], rows) == 8
    # Guard inputs are all pair products. Truncate after this batch:
    # additional exterior equations can only shrink raw projections.
    checks = 0
    for k in range(1, 5):
        n = k+2
        qs = [{(1 << a) | (1 << b)} for a, b in combinations(range(n), 2)]
        for d in range(k+1):
            for group in combinations(range(len(qs)), d):
                assert not profile(n, qs, set(), group)[0]
                checks += 1
    print("Pair fibers through 12 pairs, largest coverage:", coverage)
    print("Groups with zero private projection in the pair guard:", checks)


def test_restrictions():
    # One block, all affine hyperplanes and all groups with quadratic
    # rank at most one, including groups with many dependent products.
    n = 4
    qs = [{a | b} for a, b in combinations(bits((1 << n)-1), 2)]
    cases = large = 0
    for row in range(1, 1 << n):
        for rhs in (0, 1):
            x, vs = solve((1 << n)-1, [(row, rhs)])
            forms = {b: linear(sum(1 << i for i, v in enumerate(vs) if b & v),
                               int(bool(x & b))) for b in bits((1 << n)-1)}
            restricted = [substitute(q, forms) for q in qs]
            for mask in range(1 << len(qs)):
                a = [i for i in range(len(qs)) if mask >> i & 1]
                if len(split_equations([], [restricted[i] for i in a])[1]) <= 1:
                    assert not profile(n-1, restricted, set(), a)[0]
                    large += len(a) > 1
                    cases += 1
    print("Hyperplane groups of rank at most one, nonsingletons:", cases, large)


def test_grid():
    total = 0
    for m in range(6, 9):
        n = 2*m
        full = (1 << n)-1
        half = (1 << m)-1
        d = 4
        seen = set()
        zeros = all_flags = 0
        for x in range(1 << n):
            y = x
            for _ in range(d):
                for i in range(1, n):
                    y ^= ((y >> (i-1)) & 1) << i
            restored = (y ^ (y << d)) & full
            assert restored == x
            word = (restored ^ (restored << 1)) & full
            a, b = word & half, word >> m
            p = sum(1 << j for j in range(5, m) if a & ((1 << j)-1) == (1 << j)-1)
            seen.add((a, b ^ p))
            flags = a | (b ^ p)
            accept = flags.bit_count() > 4
            if x.bit_count() <= 2:
                assert not accept
            zeros += not accept
            all_flags += flags == half
            total += 1
        assert len(seen) == 1 << n
        assert zeros == sum(comb(m, j)*3**j for j in range(5))
        assert all_flags == 3**m
    print("Grid and polynomial change, input words:", total)


def test_scores(rng):
    cases = positive = negative = 0
    for n in range(3, 8):
        for j in range(40):
            rows = independent(rng.randrange(1 << n) for _ in range(2*n))
            rows = independent(rows+list(bits((1 << n)-1)))
            offset = rng.randrange(1 << n)
            threshold = 1 + j % (n//2)
            score, deficit = weight_guard(rows, threshold, offset)

            def weight(x):
                return (sum(parity(x & r) << i for i, r in enumerate(rows)) ^ offset).bit_count()

            assert deficit == sum(max(0, threshold-weight(x)) for x in range(1 << n))
            # Compare random programs and disjoint OR flags.
            if j % 4 == 0:
                qs, out = [randq(rng, n+i) for i in range(3)], randq(rng, n+3, 1)
            else:
                qs = [{1, 2, 3}, {4, 8, 12} if n > 3 else {4},
                      {1 << n, 2 << n, 3 << n}]
                out = (set(), {0}, {4 << n})[j % 3]
            ones = sum(evaluate(n, qs, out, x) and weight(x) >= threshold
                       for x in range(1 << n))
            for h in range(n):
                if (1 << h)+deficit >= 1 << n:
                    continue
                x, coverage, _ = search(n, qs, out, [(0,), (1,)], h, score, deficit)
                assert coverage > (1 << h)+deficit
                if x is not None:
                    assert weight(x) >= threshold and evaluate(n, qs, out, x)
                if (1 << n)-ones <= 1 << h:
                    assert x is not None
                    positive += 1
                if not ones:
                    assert x is None
                    negative += 1
                cases += 1
    print("Affine weight searches, few zeros, empty:", cases, positive, negative)


def test_weight_example():
    # Page 15. Each complemented OR flag is 1 + x_{2i} x_{2i+1}.
    n, m, h, threshold = 48, 24, 20, 4
    qs = [{0, 3 << (2*i)} for i in range(m)]
    levels = [{0}] + [set() for _ in range(5)]
    for i in range(m):
        for j in range(min(i+1, 5), 0, -1):
            q = levels[j] ^ mul({1 << (n+i)}, levels[j-1] ^ levels[j])
            levels[j] = {1 << (n+len(qs))}
            qs.append(q)
    score, deficit = weight_guard(list(bits((1 << n)-1)), threshold)
    zeros = (sum(comb(m, i)*3**i for i in range(5))
             + sum(comb(n, i) for i in range(threshold)))
    assert zeros <= 1 << h and (1 << h)+deficit < 1 << m
    x, covered, gain = search(n, qs, levels[5], [(i,) for i in range(m)],
                              h, score, deficit)
    assert covered == 3**m and gain == m and x.bit_count() >= threshold
    assert sum(((x >> (2*i)) & 3) != 3 for i in range(m)) >= 5
    print("48-bit example, zeros, coverage, witness weight:", zeros, covered, x.bit_count())


if __name__ == "__main__":
    rng = Random(144)
    test_normalization(rng)
    test_local(rng)
    test_packing(rng)
    test_search(rng)
    test_families()
    test_scores(rng)
    test_restrictions()
    test_grid()
    test_weight_example()

