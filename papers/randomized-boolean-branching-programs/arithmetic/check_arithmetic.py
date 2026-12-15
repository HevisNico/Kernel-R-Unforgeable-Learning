"""Finite checks for the arithmetic supplement. Run with Python 3.10+ and assertions."""
import cmath
from collections import Counter
from itertools import combinations, product
from math import comb, prod, sqrt
from random import Random

rng = Random(87)


def bits(x):
    while x:
        a = x & -x
        yield a
        x ^= a


def xor_sum(values):
    z = 0
    for v in values:
        z ^= v
    return z


def span(vectors):
    xs = [0]
    for v in vectors:
        xs += [x ^ v for x in xs]
    return xs


def ksets(n, b):
    return [sum(t) for t in combinations((1 << j for j in range(n)), b)]


def sign(bit):
    return 1 - 2 * bit


def derivative(table, h):
    return [v ^ table[x ^ h] for x, v in enumerate(table)]


def difference(table, hs):
    for h in hs:
        table = derivative(table, h)
    return table


def test_translations(n, b, s):
    """Check all simultaneous shifts with overlapping cylinders and mixed bases."""
    q, d, m = 1 << n, 2 * s, n - 2
    unit = [1 << j for j in range(n)]
    gray = [x ^ (x >> 1) for x in unit]
    bases = [span(B) for B in (unit, gray, gray[::-1])[:s]]
    assert all(len(set(B)) == q for B in bases)
    # Each cylinder is inserted under every point extending its assignment.
    families = []
    for i, B in enumerate(bases):
        cyl = [[] for _ in range(q)]
        for label, (a, c) in enumerate(((0, 1), (2, 3), (0, n - 1))):
            mask = unit[a] | unit[c]
            value = unit[c] if label == 2 and i else 0
            for x in range(q):
                if x & mask == value:
                    cyl[B[x]].append((q - 1 - mask, sign(label == 2)))
        assert max(map(len, cyl)) >= 2
        families.append(cyl)
    signs = [int(x == q - 1) ^ ((x >> 1) & 1) for x in range(q)]
    masks = ksets(n, b)
    M = len(masks)

    def column(i, z, I, J):
        # Exhaust the auxiliary Rademacher signs. Each term in the product
        # can see just one of the two sets. The diagonal must survive alone.
        terms = families[i][z]
        observed = 0
        for sigma in product((-1, 1), repeat=len(terms)):
            left = sum(t * w for t, (u, w) in zip(sigma, terms) if not I & ~u)
            right = sum(t for t, (u, _) in zip(sigma, terms) if not J & ~u)
            observed += left * right
        expected = sum(w for u, w in terms if not (I | J) & ~u)
        assert observed == expected * (1 << len(terms))
        return expected

    columns = {(i, z, I, J): column(i, z, I, J)
               for i in range(s) for z in range(q) for I in masks for J in masks}
    baseline = sum(sign(signs[x]) * prod(sum(w for _, w in C[x]) for C in families)
                   for x in range(q))
    assert baseline != 0
    total = 0
    for I in product(masks, repeat=d):
        delta = [B[I[2*i] ^ I[2*i+1]] for i, B in enumerate(bases)]
        shift = xor_sum(delta)
        for x in range(q):
            y = x ^ shift
            val = sign(signs[y])
            for i, C in enumerate(families):
                l, r = I[2*i:2*i+2]
                direct = sum(w for u, w in C[y] if not (l | r) & ~u)
                via_base = columns[i, y ^ delta[i], l, r]
                assert direct == via_base
                val *= via_base
            total += val
    assert total == baseline * comb(m, b)**d

    # Integrate the box by merging identical truth tables after each derivative.
    hist = Counter({tuple(signs): 1})
    for j in range(d):
        B = bases[j // 2]
        steps = Counter(B[I ^ J] for I in masks for J in masks)
        assert max(steps.values()) == M
        nxt = Counter()
        for table, count in hist.items():
            for h, freq in steps.items():
                nxt[tuple(derivative(table, h))] += count * freq
        hist = nxt
    box = sum(c * (q - 2 * sum(t)) for t, c in hist.items())
    den = q * M ** (2*d)
    assert sum(hist.values()) * q == den and box >= 0
    A2 = prod(max(map(len, C))**2 for C in families)
    assert (abs(baseline) * comb(m, b)**d)**(1 << d) * den <= (
        q * M**d * A2)**(1 << d) * box
    print(f"{s} families, n={n}, b={b}: {q*M**d} translated words, "
          f"{den} weighted box terms, signed sum {baseline}")


def field(n, poly):
    q = 1 << n

    def mul(a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= poly
        return result

    def power(x, e):
        y = 1
        while e:
            if e & 1:
                y = mul(x, y)
            x = mul(x, x)
            e >>= 1
        return y

    def trace(x):
        total = 0
        for _ in range(n):
            total ^= x
            x = mul(x, x)
        assert total in (0, 1)
        return total

    assert all(mul(x, power(x, q-2)) == 1 for x in range(1, q))
    return q, mul, power, trace


def independent(n, d):
    while True:
        hs = [rng.randrange(1 << n) for _ in range(d)]
        if len(set(span(hs))) == 1 << d:
            return hs


def test_field(n, poly):
    q, mul, power, trace = field(n, poly)
    units = [1 << i for i in range(n)]
    radicals = Counter()
    count = 0
    max_sum = 0
    for lam in (1, 7, q - 2):
        f = [trace(mul(lam, power(x, 31))) for x in range(q)]
        inv = [trace(mul(lam, power(x, q-2))) for x in range(q)]
        mask = [int(x & 43 == 43) ^ (x >> 2 & 1) for x in range(q)]
        for _ in range(24):
            hs = independent(n, 4)
            g = difference(f, hs[:3])
            radical = 0
            for v in range(q):
                row = sum((g[0] ^ g[v] ^ g[u] ^ g[u ^ v]) << i
                          for i, u in enumerate(units))
                radical += row == 0
                count += 1
            assert 8 <= radical <= 256
            radicals[radical] += 1
            a = derivative(g, hs[3])
            assert sum(a) in (0, q//2, q)
            val = difference(inv, hs)
            assert len(set(difference(mask, hs))) == 1
            masked = difference([a ^ b for a, b in zip(inv, mask)], hs)
            assert abs(q - 2 * sum(val)) == abs(q - 2 * sum(masked))
            poles = set(span(hs))
            complete = sum(sign(v) for x, v in enumerate(val) if x not in poles)
            assert complete**2 <= (2 * len(poles) - 1)**2 * q
            max_sum = max(max_sum, abs(complete))
    print(f"F_2^{n}: {count} last directions, radicals {sorted(radicals.items())}, "
          f"max absolute sum off the 16 poles {max_sum}")


def leg(x, p):
    value = pow(x % p, (p-1)//2, p)
    return -1 if value == p - 1 else value


def test_legendre(n, p):
    q = 1 << n
    assert q < p < 2*q and all(p % j for j in range(2, int(sqrt(p))+1))
    cells = cases = 0
    for _ in range(100):
        hs = independent(n, 4)
        V = span(hs)
        union = 0
        for v in hs:
            union |= v
        offset = rng.randrange(p-q+1)
        table = [leg(offset + x, p) or 1 for x in range(q)]
        delta = difference([(1-c)//2 for c in table], hs)
        for z in span(list(bits(union))):
            shifts = [sum(-u if z & u else u for u in bits(v)) for v in V]
            assert len(set(c % p for c in shifts)) == 16
            cells += 1
            for rest in span(list(bits(q-1-union))):
                x = rest | z
                assert [x ^ v for v in V] == [x+c for c in shifts]
                values = [offset+x+c for c in shifts]
                # The sign at zero is +1.
                assert sign(delta[x]) == leg(prod(y or 1 for y in values), p)
                cases += 1
    print(f"Legendre p={p}: {cells} digit cells, {cases} binary words")


def test_digits(n):
    q = 1 << n
    w = [cmath.exp(2j*cmath.pi*r/q) for r in range(q)]
    for U in range(q):
        E = span(list(bits(q-1-U)))
        norm = sum(abs(sum(w[(r*x) % q] for x in E)) for r in range(q))/q
        factored = sum(prod(abs(1+w[(r*u) % q]) for u in bits(q-1-U))
                       for r in range(q))/q
        assert abs(norm-factored) < 1e-8
        runs = [len(t) for t in format(U, f'0{n}b').split('1') if t]
        assert norm <= prod(4*(1+t) for t in runs) + 1e-8
    print(f"Dyadic Fourier norms: all {q} free-position patterns at n={n}")


def test_counts():
    for k in (192, 256, 511):
        for log_s in (0, k, 100*k):
            n, S = 1 << (70*k+log_s), 1 << log_s
            R = 1 << (4*k)
            m = n >> (k+1)
            b = n >> (64*k+256)
            assert 0 < 2*b <= m
            assert R * (S + 2) <= b//2
    for r in range(1, 8):
        counts = []
        for x in range(1 << (2*r)):
            above = x >> r
            prefixes = prod(2-((x >> i) & 1)-((above >> i) & 1) for i in range(r))
            if x == 0:
                assert prefixes == 1 << r
            counts.append(prefixes if above == (1 << r)-1 else 0)
        assert max(counts) == sum(counts) == 1
    print("Record budget: 9 parameter sets. Ambiguity example: 1 through 7 pairs.")


def test_clock(n, poly):
    """Time is the number of layers. A free layer index can encode a full tree."""
    size, _, power, _ = field(n, poly)
    target = [power(x, size-2) & 1 for x in range(size)]
    # State 0 is active. States 1..n wait for a right child at that depth.
    # The two terminal states carry the result through every remaining layer.
    terminal = n + 1
    width = n + 3
    schedule = []

    def preorder(depth, prefix, right):
        schedule.append((depth, right, target[prefix] if depth == n else None))
        if depth < n:
            preorder(depth+1, prefix, False)
            preorder(depth+1, prefix | (1 << depth), True)

    preorder(0, 0, False)
    assert len(schedule) == 2*size - 1
    # Compile a nonuniform transition table. Only the layer index and state
    # select the transition. No prefix, stack or input index is stored at run time.
    layers = []
    for depth, right, out in schedule:
        transitions = [(None, state, state) for state in range(width)]
        active = (depth, 0, depth+1) if depth < n else (None, terminal+out, terminal+out)
        transitions[0] = active
        if right:
            transitions[depth] = active
        layers.append(transitions)

    for x in range(size):
        state = reads = 0
        for layer in layers:
            addr, left, right = layer[state]
            if addr is None:
                state = left
            else:
                reads += 1
                state = right if x >> addr & 1 else left
        assert reads == n and state == terminal + target[x]
    print(f"clock n={n}: {(width-1).bit_length()} bits, {n} reads, "
          f"{len(layers)} layers, {size}/{size} correct")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the finite checks")
    test_translations(5, 2, 2)
    test_translations(4, 1, 3)
    for n, poly in ((9, 0x211), (10, 0x409), (11, 0x805)):
        test_field(n, poly)
        test_clock(n, poly)
    test_legendre(8, 257)
    test_legendre(11, 2053)
    test_digits(8)
    test_counts()
    print("All finite checks passed.")
