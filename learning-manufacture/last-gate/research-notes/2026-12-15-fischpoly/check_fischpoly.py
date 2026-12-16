#!/usr/bin/env python3
"""Finite checks for FischPoly and the last negation.
Run python3 check_fischpoly.py with Python 3.10 or later (standard library).
These checks exercise examples. The general claims require mathematical review.
"""
from itertools import product
from math import prod
from random import Random

if not __debug__:
    raise RuntimeError("The checks require assertions. Run Python without -O.")


def factors(n):
    k = 2
    while k * k <= n:
        if n % k == 0:
            yield k
            while n % k == 0:
                n //= k
        k += 1
    if n > 1:
        yield n


def generator(p):
    assert list(factors(p)) == [p]
    primes = list(factors(p - 1))
    return next(g for g in range(2, p) if all(pow(g, (p-1)//l, p) != 1 for l in primes))


# Polynomials use increasing powers of X. The empty list represents zero.
def trim(f):
    while f and f[-1] == 0:
        f.pop()
    return f


def plus(f, h, p, a=1):
    g = f + [0] * max(0, len(h) - len(f))
    for j, b in enumerate(h):
        g[j] = (g[j] + a*b) % p
    return trim(g)


def mul(f, h, p):
    g = [0] * (len(f) + len(h))
    for i, a in enumerate(f):
        for j, b in enumerate(h):
            g[i+j] += a*b
    return trim([a % p for a in g])


def rem(f, h, p):
    g = list(f)
    inv = pow(h[-1], -1, p)
    while len(g) >= len(h):
        k, a = len(g)-len(h), g[-1]*inv % p
        for j, b in enumerate(h):
            g[k+j] = (g[k+j]-a*b) % p
        trim(g)
    return g


def power_mod(f, m, h, p):
    a = [1]
    while m:
        if m & 1:
            a = rem(mul(a, f, p), h, p)
        f = rem(mul(f, f, p), h, p)
        m >>= 1
    return a


def irreducible(f, p):
    # A reducible polynomial has an irreducible factor of degree i <= deg(f)/2.
    # Such a factor divides X^(p^i) - X. Test the gcd at each possible degree.
    assert len(f) > 1
    x = y = [0, 1]
    for _ in range((len(f)-1)//2):
        y = power_mod(y, p, f, p)
        a, b = f, plus(y, x, p, -1)
        while b:
            a, b = b, rem(a, b, p)
        if len(a) > 1:
            return False
    return True


def value(f, x, p):
    y = 0
    for a in reversed(f):
        y = (y*x+a) % p
    return y


def prescribed(vals, D, p, used, rng):
    assert D >= len(vals)
    # Interpolate at 0, ..., d-1. Add a random monic multiple of the product
    # of the corresponding linear factors to preserve every prescribed value.
    base, modulus = [], [1]
    for i, a in enumerate(vals):
        c = (a - value(base, i, p))*pow(value(modulus, i, p), -1, p) % p
        base = plus(base, modulus, p, c)
        modulus = mul(modulus, [(-i) % p, 1], p)
    for trial in range(1, 100000):
        z = [rng.randrange(p) for _ in range(D - len(vals))] + [1]
        f = plus(base, mul(modulus, z, p), p)
        if f not in used and irreducible(f, p):
            assert len(f) == D+1 and f[-1] == 1
            assert [value(f, i, p) for i in range(len(vals))] == vals
            return f, trial
    raise RuntimeError("No unused irreducible found within the trial limit")


def candidate(fs, bits, p):
    u, v = fs[0], [1]
    for f, b in zip(fs[1:], bits, strict=True):
        if b:
            u = mul(u, f, p)
        else:
            v = mul(v, f, p)
    a = mul(plus(u, v, p, -1), [pow(2, -1, p)], p)
    b = mul(plus(u, v, p), [pow(2, -1, p)], p)
    return mul(a, a, p), mul(b, b, p)


def exhaustive_square_test():
    # Two bits and a table. All three linear factors take value 1 at zero.
    # This toy instance satisfies the square lemma outside the main parameter range.
    p, t = 37, 7
    g = generator(p)
    fs = [[1, (pow(g, k, p)-1) % p] for k in (4, 1, 2)]
    H = [1]
    for f in fs:
        H = mul(H, f, p)
    sq = {a*a % p for a in range(p)}
    allowed = [{y for y in sq if (y+value(H, x, p)) % p in sq} for x in range(p)]
    allowed[0] = {0}
    codes = {}
    for bits in product(range(2), repeat=2):
        y, z = candidate(fs, bits, p)
        assert plus(y, H, p) == z and len(y) <= t
        code = value(y, 1, p)
        assert code in allowed[1] and code not in codes
        codes[code] = tuple(value(y, x, p) for x in range(p))
    # The anchor and both square tests should leave precisely four polynomials
    # even before imposing a table at x=1.
    nodes = sorted(range(p), key=lambda x: (len(allowed[x]), x))[:t]
    rest = [x for x in range(p) if x not in nodes]
    lagrange = {}
    for x in rest:
        lagrange[x] = [prod((x-j)*pow(i-j, -1, p) for j in nodes if j != i) % p
                       for i in nodes]
    survivors = set()
    tested = 0
    for ys in product(*(allowed[x] for x in nodes)):
        tested += 1
        for x in rest:
            z = sum(u*v for u, v in zip(lagrange[x], ys)) % p
            if z not in allowed[x]:
                break
        else:
            values = dict(zip(nodes, ys))
            values.update({x: sum(u*v for u, v in zip(lagrange[x], ys)) % p for x in rest})
            survivors.add(tuple(values[x] for x in range(p)))
    assert survivors == set(codes.values()) and len(survivors) == 4
    for mask in range(16):
        support = {k for i, k in enumerate(codes) if mask >> i & 1}
        assert {y for y in survivors if y[1] in support} == {codes[k] for k in support}
    assert tested == 531441
    assert list(codes) == [16, 36, 11, 27]
    print(f"Squares | p={p}, t={t}, g={g}, nodes {nodes}, {tested} interpolations, "
          f"{len(survivors)} survivors, 16 tables. Codes in bit tuple order {list(codes)}")


def or_projection_test():
    # Four copies of POLY(3,2) in two groups with two addresses each.
    # Check the polynomial identities and every programmed read directly
    # without building the full p by p matrix.
    rng = Random(20261215)
    q, s, J, M = 3, 2, 2, 2
    e = (q-1).bit_length()
    v, d = 2 + s*e, 1 + J*q
    D = 2*d + 4
    t = 2*(v+1)*D + 1
    lower = 64*t*t*t.bit_length()
    p = next(z for z in range(lower+1, 2*lower+1, 2) if list(factors(z)) == [z])
    g = generator(p)
    m = (p*p).bit_length()+1
    assert (1 << (m-1)) > p*p
    B = 1 + s*e*(q-1)
    weights = []
    for j, x in product(range(J), range(q)):
        # Bit order is group, local address, then coefficients in binary.
        w = [M*B*(1-2*j), 1] + [M*((2**k * x**i) % q) for i in range(s) for k in range(e)]
        W = sum(map(abs, w))
        assert 4*W+2 < p-1
        weights.append([W+1]+w)
    fs, trials = [], 0
    for col in zip(*weights):
        f, steps = prescribed([1]+[pow(g, a, p) for a in col], D, p, fs, rng)
        fs.append(f)
        trials += steps
    H = [1]
    for f in fs:
        H = mul(H, f, p)
    tables = []
    for (j, x), row in zip(product(range(J), range(q)), weights):
        table = {}
        for a in range(2*B*M):
            if (a % (M*B)) > sum(row[2:]):
                continue  # This offset exceeds the range for this group distance.
            u = row[0]+a-j*M*B
            z = (pow(g, u, p)-pow(g, sum(row)-u, p))**2 * pow(4, -1, p) % p
            group_distance, code = divmod(a, M*B)
            number, l = divmod(code, M)
            cell = None if group_distance else (j*M+l, x, number % q)
            assert z not in table
            table[z] = cell
        tables.append(table)
    projected = set()
    for bits in product(range(2), repeat=v):
        y, z = candidate(fs, bits, p)
        assert len(y) <= t and plus(y, H, p) == z and value(y, 0, p) == 0
        reads = [tables[i-1][value(y, i, p)] for i in range(1, d)]
        coeffs = [sum(bits[2+i*e+k] << k for k in range(e)) % q for i in range(s)]
        target = frozenset((bits[0]*M+bits[1], x, value(coeffs, x, q)) for x in range(q))
        assert frozenset(z for z in reads if z is not None) == target
        projected.add(target)
    reference = {frozenset((j, x, (a+b*x) % q) for x in range(q))
                 for j, a, b in product(range(J*M), range(q), range(q))}
    # Equality of the monomial families covers all 2^36 Boolean inputs.
    assert projected == reference and len(reference) == 36
    print(f"OR projection | p={p}, t={t}, m={m}, D={D}, {v+1} irreducibles in {trials} trials, "
          f"{1<<v} assignments, {len(projected)} distinct monomials on {J*M*q*q} bits.")


def regular_test(residue):
    """Two-input XOR with the same number of allowed symbols in every row.
    Represent ordinary rows by y/P(x) and the quadratic character of P(x).
    Find degree-five factors directly and test each one for irreducibility.
    """
    t, d, D = 31, 4, 5
    lower = 64*t*t*t.bit_length()
    p = next(z for z in range(lower+residue, 2*lower, 4) if list(factors(z)) == [z])
    assert p % 4 == residue and 2*3*D < t
    g, k = generator(p), (p+3)//4
    rng = Random(5800+residue)
    fs = []
    for exps in [(2, 2, 4), (1, 0, 1), (0, 1, 2)]:
        f, _ = prescribed([1]+[pow(g, z, p) for z in exps], D, p, fs, rng)
        fs.append(f)
    P = [1]
    for f in fs:
        P = mul(P, f, p)
    # Tabulate the quadratic character, including its value at zero.
    chi = [-1]*p
    for i in range((p+1)//2):
        chi[i*i % p] = 1
    chi[0] = 0
    both = {}
    extras = {}
    for sign in (-1, 1):
        a = {r for r in range(p) if chi[r] != -sign and chi[(r+1) % p] != -sign}
        assert 4*len(a) == p+1+sign*(1+chi[-1])
        both[sign] = a
        if len(a) < k:
            assert len(a) == k-1
            for side in (0, 1):
                extras[sign, side] = next(r for r in range(p)
                                          if chi[(r+side) % p] == -sign and
                                          chi[(r+1-side) % p] != -sign)
    bad = [d, d]
    for x in range(d, p):
        sign = chi[value(P, x, p)]
        assert sign != 0
        if len(both[sign]) < k:
            side = int(bad[0] > bad[1])
            assert extras[sign, side] not in both[sign]
            bad[side] += 1
    assert 3 * max(bad) < p
    for count in bad:
        gap = p-2*count-(t-1)
        assert gap > 0 and gap**2 > (t-2)**2*p
    ys = {}
    for b in product(range(2), repeat=2):
        y, z = candidate(fs, b, p)
        assert len(y) <= t and plus(y, P, p) == z
        ys[b] = tuple(value(y, j, p) for j in range(d))
    filler = []
    for j in range(d):
        h = value(P, j, p)
        count = k-(2 if j == 3 else 1)
        filler.append(set())
        for z in range(p):
            if chi[z] == -1 or chi[(z+h) % p] == -1:
                filler[-1].add(z)
                if len(filler[-1]) == count:
                    break
    for a, b in product(range(2), repeat=2):
        rows = [{0}, {ys[a, 0][1]}, {ys[0, b][2]}, {ys[0, 1][3], ys[1, 0][3]}]
        rows = [r | f for r, f in zip(rows, filler)]
        assert all(len(r) == k for r in rows)
        accepted = {bits for bits, y in ys.items() if all(z in r for z, r in zip(y, rows))}
        assert accepted == ({(a, b)} if a != b else set())
    print(f"Regular rows | p={p}, t={t}, row weight {k}, "
          f"exception bounds {bad}, all four XOR inputs passed.")


def simulation_test(m):
    # An integer packs the truth table of one wire over all 2^n inputs.
    # The simulator uses a NOT gate only to complement each rank bit.
    from functools import reduce, cache
    from operator import or_, and_
    n, B, r = (1 << m)-1, 1 << (m-2), m-1
    a = 2*B-3
    d = 4
    N = 1 << n
    one = (1 << N)-1

    def mask(pred):
        # Build the table byte by byte to avoid repeated large shifts.
        data = bytearray(N//8)
        for x in range(N):
            if pred(x):
                data[x//8] |= 1 << (x % 8)
        return int.from_bytes(data, "little")

    inputs = [mask(lambda x: x >> i & 1) for i in range(n)]

    def OR(xs):
        return reduce(or_, xs, 0)

    def AND(xs):
        return reduce(and_, xs, one)

    @cache
    def thresholds(omit):
        t = [one] + [0]*(n+1)
        for j, u in enumerate(inputs):
            if j not in omit:
                t = [one]+[b | (c & u) for b, c in zip(t[1:], t[:-1])]
        return t

    def rank(w):
        return (w + int(w <= a))//2

    T = thresholds(())
    R = [T[next(w for w in range(n+1) if rank(w) >= i)] for i in range(2*B)]
    neg = {}
    for j in reversed(range(r)):
        bit = OR(R[(2*u+1) << j] & AND(neg[k] for k in range(j+1, r)
                                      if not (u >> (k-j-1) & 1))
                 for u in range(1 << (r-j-1)))
        neg[j] = one ^ bit
        assert bit == mask(lambda x: rank(x.bit_count()) >> j & 1)
    le = []
    for i in range(2*B):
        term = AND(neg[j] for j in range(r) if not (i >> j & 1))
        le.append(term | (le[-1] if le else 0))
        assert le[i] == mask(lambda x: rank(x.bit_count()) <= i)

    @cache
    def rel(omit, delta=0):
        ts = thresholds(omit)
        return OR(ts[2*k+delta] & le[k] for k in range(2*B))

    def dual(h, pos, negated):
        # Use full DNF with negative literals even for monotone h.
        return OR(AND(pos[i] if z >> i & 1 else negated[i] for i in range(d))
                  for z in range(1 << d) if (h >> z & 1))

    low = mask(lambda x: x.bit_count() <= a and x.bit_count() % 2 == 0)
    high = mask(lambda x: x.bit_count() > a)
    slices = [mask(lambda x: (x & ((1 << d)-1)) == z) for z in range(1 << d)]
    cnt = 0
    for h in range(1 << (1 << d)):
        if any((h >> z & 1) and not (h >> (z | (1 << i)) & 1)
               for z in range(1 << d) for i in range(d)):
            continue
        cnt += 1
        rails = []
        for i in range(d):
            pos = [0 if i == j else inputs[j] for j in range(d)]
            minus = [one if i == j else rel(tuple(sorted([i, j]))) for j in range(d)]
            rails.append(rel((i,), 1) | (rel((i,)) & dual(h, pos, minus)))
        output = rel(()) & (le[B-2] | dual(h, inputs, rails))
        reference = low | (high & OR(slices[z] for z in range(1 << d) if h >> z & 1))
        assert output == reference, (h, m)
    assert cnt == 168
    print(f"Simulation | m={m}, NOT gates={len(neg)}, {cnt} monotone functions on {d} bits, "
          f"{N*cnt} correct evaluations.")


def cone_test():
    # Section 7. Bit vectors cover every input x >= x0 at once.
    rng = Random(9348)
    n = 6
    N = 1 << n
    one = (1 << N)-1
    xs = [sum(1 << x for x in range(N) if x >> j & 1) for j in range(n)]
    cones = [sum(1 << x for x in range(N) if x0 & x == x0) for x0 in range(N)]
    for _ in range(1024):
        gates = [(rng.choice("&|!"), rng.randrange(i), rng.randrange(i))
                 for i in range(n, n+24)]
        wires = list(xs)
        neg = []
        for op, i, j in gates:
            if op == '!':
                wires.append(one ^ wires[i])
                neg.append(wires[-1])
            else:
                wires.append((wires[i] & wires[j]) if op == '&' else (wires[i] | wires[j]))
        for x0 in range(N):
            equal, smaller, larger = one, 0, 0
            frozen, extra = list(xs), 0
            for z in neg:
                if z >> x0 & 1:
                    smaller |= equal & (one ^ z)
                    equal &= z
                else:
                    larger |= equal & z
                    equal &= one ^ z
            assert not (larger & cones[x0])
            for op, i, j in gates:
                if op == '!':
                    bit = (wires[len(frozen)] >> x0) & 1
                    if bit:
                        extra |= frozen[i]
                    frozen.append(bit*one)
                else:
                    frozen.append((frozen[i] & frozen[j]) if op == '&' else
                                  (frozen[i] | frozen[j]))
            assert ((extra | frozen[-1]) ^ (smaller | wires[-1])) & cones[x0] == 0
    print(f"Lexicographic comparison | 1024 circuits, {1024*3**n} comparable pairs.")


def packing_counts(L):
    # Check the parameter inequalities without searching for large primes.
    # Use conservative bounds for 2^(L-1) <= p < 2^L.
    u = L * (L.bit_length())
    q_upper = 128*u*u*u.bit_length()
    e = (q_upper-1).bit_length()
    V = u*e + 2*L
    B = 1+u*e*(q_upper-1)
    # Lower bound on the outer t in the paper when ceil(log2 p) = L.
    from math import isqrt
    t = isqrt((1 << (L-1))//(128*L))

    def pow_floor(b):
        assert b > 0
        return 1 << (b.bit_length()-1)

    J = pow_floor(t//(32*(V+1)*q_upper))
    M = pow_floor((1 << (L-1))//(8*(L+1)*B))
    D = 2*(1+J*q_upper)+4
    assert 2*(V+1)*D < t
    assert 4*(M*(L+1)*B-1)+2 < (1 << (L-1))-1
    assert J.bit_length()-1 + M.bit_length()-1 <= 2*L
    print(f"Parameters | L={L}, log2(JM) >= {(J*M).bit_length()-1}, "
          f"log2 of the monotone size bound = {3*u-1}.")


if __name__ == "__main__":
    exhaustive_square_test()
    or_projection_test()
    for mod4 in (1, 3):
        regular_test(mod4)
    for m in (3, 4):
        simulation_test(m)
    cone_test()
    for L in (512, 2048):
        packing_counts(L)
    print("All finite checks passed.")
