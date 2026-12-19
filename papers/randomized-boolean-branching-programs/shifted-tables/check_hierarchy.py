"""Finite checks for A degree hierarchy for replaying failures.

Use Python 3.10+ with assertions. A binary polynomial is a set of monomial
masks. The constant monomial has mask zero. Polynomials are multilinear.
"""
from collections import Counter
from itertools import combinations, islice, product
from random import Random

from check_coordinates import ball, encode, span
from check_escape import insert, modulus, mul, pack, parity, rank, tapes
from check_oracle import walsh
from check_replay import Replay, columns, gate


ZERO, ONE = frozenset(), frozenset([0])


def bit(i):
    return frozenset([1 << i])


def times(a, b):
    out = set()
    for x in a:
        for y in b:
            out.symmetric_difference_update([x | y])
    return frozenset(out)


def value(p, x):
    return sum(x & u == u for u in p) & 1


def degree(p):
    return max((u.bit_count() for u in p), default=0)


def parts(p, z):
    return (frozenset(u for u in p if not u & z),
            frozenset(u ^ z for u in p if u & z))


def replace(p, z, v):
    p0, p1 = parts(p, z)
    return p0 ^ times(p1, v)


def binary(a, b, truth):
    # Four bits in the order (0,0), (1,0), (0,1), (1,1).
    y = ONE if truth & 1 else ZERO
    if parity(truth & 3):
        y ^= a
    if parity(truth & 5):
        y ^= b
    if parity(truth):
        y ^= times(a, b)
    return y


def equations(model):
    """Expand only affine substitutions. Retained gates stay formal."""
    forms = {j: bit(j) for j in range(model.n)}
    forms[model.N] = ONE
    gates, errors = [], {}
    for j, (a, b, truth) in model.rules.items():
        lhs = binary(forms[a], forms[b], truth)
        if j in model.saved:
            y = ZERO
            for i, f in forms.items():
                if model.saved[j] >> i & 1:
                    y ^= f
            forms[j] = y
            errors[j] = y ^ lhs
        else:
            gates.append((1 << j, forms[a], forms[b], truth))
            forms[j] = bit(j)
    return gates, errors


def eliminate(eqs):
    """Solve affine equations, using the largest bit as pivot."""
    pivots = {}
    for row in eqs:
        assert degree(row) <= 1
        while row:
            z = max(row)
            if not z:
                return None
            if z not in pivots:
                pivots[z] = row ^ {z}
                break
            row ^= pivots[z] ^ {z}
    return pivots


def leaves(n, gates, objective, counts):
    """Page 2. Return an affine parametrization and readout per leaf."""
    todo = [(len(gates), objective, ())]
    while todo:
        end, p, eqs = todo.pop()
        basis = eliminate(eqs)
        if basis is None:
            continue
        for z in sorted(basis, reverse=True):
            p = replace(p, z, basis[z])
        if not end:
            free = tuple(1 << i for i in range(n) if 1 << i not in basis)

            def point(mask):
                x = encode(mask, free)
                for z in sorted(basis):
                    x |= z*value(basis[z], x)
                return x

            origin = point(0)
            dirs = tuple(point(1 << i) ^ origin for i in range(len(free)))
            assert degree(p) <= 2 and all(u < 1 << n for u in p)
            yield origin, dirs, p
            continue

        z, a, b, truth = gates[end-1]
        g = binary(a, b, truth)
        after = tuple(replace(e, z, g) for e in eqs)
        poly = replace(p, z, g)
        if any(degree(e) > 1 for e in after):
            counts[1] += 1
            for c in (ZERO, ONE):
                branch = binary(c, b, truth)
                new = tuple(replace(e, z, branch) for e in eqs)
                todo.append((end-1, replace(p, z, branch), new+(a ^ c,)))
        elif degree(poly) > 2:
            counts[2] += 1
            p0, coefficient = parts(p, z)
            for c in (ZERO, ONE):
                todo.append((end-1, p0 ^ times(c, g), after+(coefficient ^ c,)))
        else:
            counts[0] += 1
            todo.append((end-1, poly, after))


def solve(model):
    """Return a verified witness, or None under the replay promises."""
    if model.input_hit is not None:
        return model.input_hit
    gates, errors = equations(model)
    for p in errors.values():
        for x, dirs, f in leaves(model.n, gates, p, [0]*3):
            for mask in ball(len(dirs), 2):
                y = x ^ encode(mask, dirs)
                if value(f, y):
                    assert model.accepts(y)
                    return y
    return None


def hidden_list(n, D, s):
    """Page 3 for integer degree and excess bounds. Use the cube if shorter."""
    assert n >= 1 and D >= 1 and s >= 0
    # q >= n / eta with eta = (2^(-s-4)/16)^(2^(D-1)).
    if D >= n.bit_length()+1:
        yield from range(1 << n)
        return
    log_q = (n-1).bit_length() + ((s+8) << (D-1))
    if 2*D*log_q >= n:
        yield from range(1 << n)
        return
    q = 1 << log_q
    mod = modulus(q)

    def visit(left, x):
        if not left:
            yield x
        else:
            for word in tapes(n, q, mod):
                yield from visit(left-1, x ^ word)

    yield from visit(D, 0)


def check_model(model, stats):
    gates, errors = equations(model)
    assert model.input_hit is None
    n = model.n
    expected = [model.substitute(x)[1] for x in range(1 << n)]
    for j, p in errors.items():
        seen = set()
        for x, dirs, f in leaves(n, gates, p, stats):
            for d in span(dirs):
                y = x ^ d
                assert y not in seen and value(f, y) == (expected[y] >> j & 1)
                seen.add(y)
        assert len(seen) == 1 << n
    assert (solve(model) is not None) == any(expected)


def check_backwards():
    stats = [0]*3
    # Direct formal example with the same coefficient on all products.
    m = 5
    gates = [(1 << (2*m+1+j), bit(2*j), bit(2*j+1), 8) for j in range(m)]
    poly = times(bit(2*m), frozenset(z for z, _, _, _ in gates))
    cases = list(leaves(2*m+1, gates, poly, stats))
    assert len(cases) == 2 and stats[2] == 1
    for origin, dirs, f in cases:
        for d in span(dirs):
            y = origin ^ d
            assert value(f, y) == (y >> (2*m))*parity((y & (y >> 1)) & 0x155)

    # Reconstruct a circuit from its failed rows. Four separate mask
    # bits keep all triples unchanged when conditioning on rejection.
    n = 9
    rng = Random(621)
    for trial in range(60):
        pool = list(range(5))
        rules = []
        if trial == 0:
            rules = [(0, 1, 8), (2, 3, 8), (9, 10, 8), (11, 4, 8)]
        else:
            for j in range(rng.randrange(4, 12)):
                a, b = rng.sample(pool, 2)
                rules.append((a, b, rng.choice([8, 8, 6, 14, 2, 7])))
                pool.append(n+j)
        rules.append((n+len(rules)-1, 5, 6))
        N = n+len(rules)
        terminal = (1 << (N-1)) | (7 << 6)
        rows = []
        for x in range(1 << n):
            y = x
            for i, rule in enumerate(rules, n):
                y |= gate(y, rule) << i
            rows.append(y)
        failed = [y for y in rows if not parity(y & terminal)]
        model = Replay(n, N, failed, terminal)
        assert all(model.actual(x) == y for x, y in enumerate(rows))
        if model.input_hit is None:
            check_model(model, stats)
        else:
            assert model.accepts(solve(model))
    assert all(stats)
    print(f"Backward search: 60 replays, splits on parents {stats[1]}, coefficients {stats[2]}")
    print(f"Common coefficient: {m} disjoint products, {len(cases)} leaves")


def shares(x, r):
    return r | ((x ^ parity(r)) << 3)


def decoder(w):
    """Page 4 with Q the identity on four bits and three masks per bit.

    Parameters from low to high: b, z, rho and the masks of the z shares.
    Keep A, B, Z and all three XORs for each recovered old input.
    """
    row = 0
    for j in range(4):
        b, z = (w >> j) & 1, (w >> (4+j)) & 1
        B = shares(z, (w >> (20+3*j)) & 7)
        Z = shares(b, (w >> (8+3*j)) & 7)
        A = B ^ Z
        sums = pack(parity(Z & ((1 << i)-1)) for i in (2, 3, 4))
        assert sums >> 2 == b
        row |= (A | (B << 4) | (Z << 8) | (sums << 12)) << (15*j)
    return row


def check_decoder():
    # The old table contains the even b, the logical sample for z is
    # zero and the four units. Both mask vectors range over full cubes.
    images = [decoder(1 << j) for j in range(32)]
    assert decoder(0) == 0
    rng = Random(109)
    for _ in range(200):
        w = rng.getrandbits(32)
        assert decoder(w) == encode(w, images)
    full = rank([1]+[1 | (v << 1) for v in images])
    sample = [decoder(w) for w in [0, 3, 5, 9]+[1 << j for j in range(4, 32)]]
    failed = rank(1 | (v << 1) for v in sample)
    assert (failed, full) == (32, 33) and failed-4 == full-5

    # Compare every Fourier character on up to three recorded columns.
    # A surviving mask makes the character balanced in all three laws.
    # Otherwise neither z nor all four b bits may survive together.
    forms = columns(images, 60)
    checked = 0
    for order in range(1, 4):
        for probes in combinations(forms, order):
            f = encode((1 << order)-1, probes)
            if not f >> 8:
                assert not f & 240 and f & 15 != 15
            checked += 1
    print(f"Decoder: ranks {failed} and {full}, {checked} character checks through triples")


def base_map(r):
    """Return one mask per output of the one-axis encoder on page 6."""
    j = (2*r-1).bit_length()
    q = 1 << j
    mod = modulus(q)
    weights = [0]*(q-1)
    inner = []
    for _ in range(8*j):
        def score(a):
            return sum(1 << (8*j-w-parity(a & z)) for z, w in enumerate(weights, 1))

        best = min(range(q), key=score)
        inner.append(best)
        weights = [w+parity(best & z) for z, w in enumerate(weights, 1)]
    assert min(weights) >= j
    rows = []
    for x in range(q):
        powers = [1]
        for _ in range(r-1):
            powers.append(mul(powers[-1], x, q, mod))
        rows.extend(pack(parity(f & a) for a in powers) for f in inner)
    return rows


def check_code():
    r = 2
    rows = base_map(r)
    b = len(rows)
    tensor = [sum(u << (r*i) for i in range(r) if v >> i & 1)
              for v in rows for u in rows]
    G = tensor*2+[0]*3
    images = [pack(parity(g & x) for g in G) for x in range(1 << (r*r))]
    dist = min(y.bit_count() for y in images[1:])
    assert dist >= 2*(b//16)**2
    rng = Random(932)
    for _ in range(8):
        y = rng.getrandbits(len(G))
        # Fold repetitions, discard padding and transpose the two axes.
        folded = (y ^ (y >> (b*b))) & ((1 << (b*b))-1)
        out = 0
        for i, v in enumerate(rows):
            z = encode((folded >> (b*i)) & ((1 << b)-1), rows)
            for j in range(r):
                if v >> j & 1:
                    out ^= z << (r*j)
        assert out == encode(y, G)
        assert all(parity(y & img) == parity(out & x) for x, img in enumerate(images))
    print(f"Code: {r*r} bits to {len(G)}, distance {dist}, transpose checked")


def count_trace(n, x):
    """Record all inputs, partial sums and carries at a counting node."""
    if n == 1:
        return [x]
    k = n//2
    l, r = x & ((1 << k)-1), x >> k
    trace = count_trace(k, l)+count_trace(n-k, r)
    a, b = l.bit_count(), r.bit_count()
    carry = total = 0
    for i in range(n.bit_length()):
        u, v = (a >> i) & 1, (b >> i) & 1
        mid = u ^ v
        bit_out = mid ^ carry
        p, q = mid & carry, u & v
        carry = p ^ q
        trace.extend([mid, bit_out, p, q, carry])
        total |= bit_out << i
    assert total == x.bit_count() and not carry
    return trace


def count_bases(n):
    if n == 1:
        return {0: [0], 1: [1]}
    k = n//2
    left, right = count_bases(k), count_bases(n-k)
    pivots = [{} for _ in range(n+1)]
    kept = {j: [] for j in range(n+1)}
    for a, xs in left.items():
        for b, ys in right.items():
            for x, y in product(xs, ys):
                w = x | (y << k)
                if insert(pivots[a+b], 1 | (pack(count_trace(n, w)) << 1)):
                    kept[a+b].append(w)
    return kept


def check_counts():
    n = 11
    bases = count_bases(n)
    rows = [1 | (pack(count_trace(n, x)) << 1) for x in range(1 << n)]
    for j, xs in bases.items():
        assert all(x.bit_count() == j for x in xs)
        assert rank(rows[x] for x in xs) == len(xs)
        assert len(xs) == rank(row for x, row in enumerate(rows) if x.bit_count() == j)
    print(f"Count tree: {sum(map(len, bases.values()))} rows across {n+1} counts, all spans checked")


def check_signs():
    # Normalize by the rejection density. R is the inverse image of
    # zero for b=x+G^T F(z). Exhaust all degree-h polynomial signs.
    for h, m, G in [(1, 2, [1, 2, 3]), (2, 1, [1])]:
        mask = (1 << (h+1))-1
        n = m+len(G)*(h+1)
        size = 1 << n
        dist = min(sum(parity(g & v) for g in G) for v in range(1, 1 << m))

        def reject(y):
            z = y >> m
            f = pack((z >> (j*(h+1))) & mask == mask for j in range(len(G)))
            return y & ((1 << m)-1) == encode(f, G)

        R = pack(reject(y) for y in range(size))
        assert R.bit_count() << m == size
        monomials = [pack(y & v == v for y in range(size)) for v in ball(n, h)]
        tests = span(monomials)
        assert len(tests) == 1 << len(monomials)
        power = 1 << h
        worst = 0
        for sign in tests:
            restricted = R.bit_count()-2*(sign & R).bit_count()
            unconditioned = size-2*sign.bit_count()
            gap = abs((restricted << m)-unconditioned)
            worst = max(worst, gap)
            assert gap**power * power**dist <= (((1 << m)-1)*size)**power * (power-1)**dist
        print(f"Degree {h}: {len(tests)} signs, largest absolute gap {worst}/{size}")


def check_votes():
    # A two-bit output and three disjoint products. For linear votes
    # the Walsh expansion attains the lower bound on weight at margin 1.
    size = 256

    def failure(x):
        f = pack(((x >> (2+2*j)) & 3) == 3 for j in range(3))
        return x & 3 == encode(f, [1, 2, 3])

    target = [2*int(failure(x))-1 for x in range(size)]
    count = target.count(1)
    coeff = walsh(target)
    assert count == 64 and walsh(coeff) == [size*y for y in target]
    weight = sum(map(abs, coeff[1:]))
    error = max(map(abs, coeff[1:]))
    # Weight is scaled by size, discrepancy by 2*count.
    assert weight*error == 4*count*(size-count)
    assert weight == 6*size and 4*error == 2*count

    # Page 10 upper bound. Check every possible value of the decoded
    # public bits, including points outside the chosen set of centers.
    u, C = 5, [0, 7, 27]
    A = list(tapes(u, 64, modulus(64)))
    chars = [sum(1-2*parity(a & x) for a in A) for x in range(1 << u)]
    assert 4*len(C)*max(map(abs, chars[1:])) <= len(A)
    for x in range(1 << u):
        score = sum(chars[x ^ c] for c in C)
        assert 4*abs(score-len(A)*(x in C)) <= len(A)
        vote = 2*score-len(A)
        assert vote and (vote > 0) == (x in C)

    assert list(hidden_list(8, 2, 0)) == list(range(256))
    prefix = list(islice(hidden_list(32, 1, 0), 8196))
    assert prefix[:8192] == [0, 1]*4096
    assert prefix[8192:] == [0, (1 << 32)-1]*2
    print("Votes: unit-margin weight 6 is tight, 32 public patterns checked")


def disjoint_translates(E, n, order):
    """Page 12. Fix a row of W at a time by conditional expectation."""
    k = (4*sum(1 for y in ball(n, order) if y)).bit_length()
    if (1 << n) <= 4*(1 << k)*len(E)**2:
        return None   # Take the entire cube instead.
    diffs = {x ^ y for x in E for y in E}
    rows, images = [], [0]*(1 << k)
    for i in range(n):
        # A low-weight relation changes its probability only when the
        # last row in its support is chosen. It then costs zero or one.
        forbidden = Counter(encode(y, rows) for y in ball(i, order-1))
        # For Wz=d, compatible prefixes cost 2^(-(n-i-1)) each.
        # Walsh summation gives twice the count for a candidate row,
        # up to a constant shared by all candidates. Exclude z=0.
        prefixes = Counter(d & ((1 << (i+1))-1) for d in diffs)
        delta = [0]+[prefixes[x]-prefixes[x | (1 << i)] for x in images[1:]]
        costs = walsh(delta)
        best = min(range(1 << k), key=lambda v: costs[v]+(forbidden[v] << (n-i)))
        rows.append(best)
        for z in range(1 << k):
            images[z] |= parity(best & z) << i
    assert not diffs.intersection(images[1:])
    assert len(set(images)) == 1 << k
    assert all(encode(y, rows) for y in ball(n, order) if y)
    return rows, images


def check_samples():
    # Keep the first 14 field symbols. The first four already identify
    # every two-term sum with distinct locations and nonzero weights.
    n, q = 28, 4
    mod = modulus(q)

    def word(u, v):
        out = 0
        for i in range(n//2):
            out |= v << (2*i)
            v = mul(v, u, q, mod)
        return out

    pairs = [(u, word(u, v)) for u in range(q) for v in range(1, q)]
    sums = Counter(x ^ y for u, x in pairs for v, y in pairs if u != v)
    assert len(sums) == 54 and set(sums.values()) == {2}
    E = set(sums) | {0, 1, 2, 4}
    rows, images = disjoint_translates(E, n, 3)
    assert images[0] == 0 and {0, 1, 2, 4} <= E
    # Every character through order three must be balanced over the
    # translates, irrespective of the point in E from which it starts.
    assert len(rows) == n
    assert disjoint_translates(E, n, 4) is None
    print(f"Distinct samples: {len(sums)} sums, {len(E)} centers, {len(images)} disjoint translates")


def zero_on_rows(inputs, n, d):
    """Find a nonzero homogeneous binary polynomial by column elimination."""
    pivots = {}
    for variables in combinations(range(n), d):
        mask = sum(1 << v for v in variables)
        column = pack(x & mask == mask for x in inputs)
        poly = frozenset([mask])
        while column:
            j = column.bit_length()-1
            if j not in pivots:
                pivots[j] = column, poly
                break
            col, relation = pivots[j]
            column ^= col
            poly ^= relation
        else:
            assert poly and degree(poly) == d
            return poly
    raise ValueError("the block has no dependency")


def check_blocks():
    # The last four coordinates have even parity on the full rejection
    # set. A polynomial learned on the first 18 coordinates has exactly
    # the same mean on all failures as on the cube in this example.
    rng = Random(107)
    n, d, j = 6, 2, 3
    table = [x | (parity(x >> (n*j)) << (n*j+3))
             for x in rng.sample(range(1 << (n*j+3)), 10)]
    assert all(not parity(x >> (n*j)) for x in table)
    complement = ONE
    zeros = 1
    for i in range(j):
        p = zero_on_rows([x >> (n*i) for x in table], n, d)
        assert all(not value(p, x >> (n*i)) for x in table)
        zeros *= sum(not value(p, x) for x in range(1 << n))
        lifted = frozenset(v << (n*i) for v in p)
        complement = times(complement, ONE ^ lifted)
    poly = ONE ^ complement
    assert all(not value(poly, x) for x in table)
    assert degree(poly) <= j*d and zeros <= ((1 << n)-(1 << (n-d)))**j
    assert zeros == sum(not value(poly, x) for x in range(1 << (n*j)))
    print(f"Block test: zero on {len(table)} rows, {zeros} zeros on {1 << (n*j)} prefixes")


if __name__ == "__main__":
    check_backwards()
    check_decoder()
    check_code()
    check_counts()
    check_signs()
    check_votes()
    check_samples()
    check_blocks()
