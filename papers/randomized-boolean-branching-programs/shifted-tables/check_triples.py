"""Check parity restrictions and the cubic selector with Python 3.10+.

Represent binary polynomials by sets of monomial masks, numbered from bit
zero. The implemented selector assumes degree at most three.
"""
from itertools import combinations
from math import comb
from random import Random


def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b


def toggle(poly, mask):
    if mask in poly:
        poly.remove(mask)
    else:
        poly.add(mask)


def sign(poly, x):
    return (-1) ** (sum((x & a) == a for a in poly) % 2)


def diff(poly, v):
    """Compute P(x+v) + P(x). Terms without a substitution cancel."""
    out = set()
    for a in poly:
        t = a & v
        b = t
        while b:
            toggle(out, a ^ b)
            b = (b - 1) & t
    return out


def quadratic_sum(poly, n):
    """Unnormalized sign sum of a binary quadratic over all 2^n inputs."""
    assert all(a.bit_count() <= 2 for a in poly)
    adj, lin, neg = [0] * n, 0, int(0 in poly)
    for a in poly:
        if a.bit_count() == 1:
            lin |= a
        if a.bit_count() == 2:
            i, j = bits(a)
            adj[i.bit_length() - 1] |= j
            adj[j.bit_length() - 1] |= i
    pairs = 0
    for i in range(n):
        if not adj[i]:
            continue
        ei = 1 << i
        ej = adj[i] & -adj[i]
        j = ej.bit_length() - 1
        # Eliminate x_i and x_j from x_i*x_j + x_i*A + x_j*B + R to get 2*(-1)^(R+AB).
        A, B = adj[i] ^ ej, adj[j] ^ ei
        a, b = bool(lin & ei), bool(lin & ej)
        adj[i] = adj[j] = 0
        lin &= ~(ei | ej)
        neg ^= a & b
        lin ^= (B if a else 0) ^ (A if b else 0) ^ (A & B)
        for u in bits(A):
            adj[u.bit_length() - 1] ^= ei | (B & ~u)
        for u in bits(B):
            adj[u.bit_length() - 1] ^= ej | (A & ~u)
        pairs += 1
    return 0 if lin else (-1 if neg else 1) * (1 << (n - pairs))


def walsh(values):
    out = list(values)
    d = 1
    while d < len(out):
        for start in range(0, len(out), 2 * d):
            for i in range(start, start + d):
                out[i], out[i+d] = out[i] + out[i+d], out[i] - out[i+d]
        d *= 2
    return out


def tags(n):
    # Irreducible binary polynomials for the small fields used here.
    r = n.bit_length()
    if not 2 <= r <= 8:
        raise ValueError("This test supports 3 through 255 variables.")
    p = {2: 7, 3: 11, 4: 19, 5: 37, 6: 67, 7: 131, 8: 283}[r]

    def mul(a, b):
        v = 0
        while b:
            if b & 1:
                v ^= a
            b >>= 1
            a <<= 1
            if a >> r:
                a ^= p
        return v

    labels = []
    for a in range(1, n + 1):
        sq = mul(a, a)
        cube = mul(sq, a)
        labels.append(a | (cube << r) | (mul(cube, sq) << (2*r)))
    triples = {labels[i] ^ labels[j] ^ labels[k]: (i,j,k)
               for i,j,k in combinations(range(n), 3)}
    assert len(triples) == comb(n, 3)
    return labels, triples


def cubic_selector(poly, n, cross_check=False):
    """Compute the least-energy triple using autocorrelations."""
    assert n >= 4 and all(a.bit_count() <= 3 for a in poly)
    labels, triples = tags(n)
    size = 1 << (3*n.bit_length())
    rows = [sum(1 << i for i,t in enumerate(labels) if (t >> j) & 1)
            for j in range(3*n.bit_length())]
    shifts = [0]
    for v in rows:
        shifts += [u ^ v for u in shifts]
    corr = [quadratic_sum(diff(poly, v), n) for v in shifts]
    energy = walsh(corr)
    denom = size * (1 << n)
    assert min(energy) >= 0 and sum(energy) == denom
    if cross_check:
        spectrum = walsh(sign(poly, x) for x in range(1 << n))
        by_label = [0] * size
        for a, val in enumerate(spectrum):
            t = 0
            for b in bits(a):
                t ^= labels[b.bit_length()-1]
            by_label[t] += val ** 2
        assert all(u * (1 << n) == w * size for u, w in zip(energy, by_label))
    beta = min(triples, key=energy.__getitem__)
    assert energy[beta] * comb(n, 3) <= denom
    assert energy[beta] * n**3 <= 16 * denom
    return triples[beta], energy[beta] / denom


def finite_checks():
    rng = Random(20261216)
    # All four-bit predicates, regardless of degree.
    triples4 = [15 ^ (1 << i) for i in range(4)]
    for table in range(1 << 16):
        vals = [(table >> i) & 1 for i in range(16)]
        w = walsh(vals)
        assert sum(a*a for a in w[1:]) == w[0]*(16-w[0])
        for a in triples4:
            total = sum(vals[i] for i in range(16) if (i & a).bit_count() % 2 == 0)
            assert 2*total == w[0] + w[a]
    print("Verified restriction and Parseval on all 65,536 four-bit truth tables.")
    tri_sum = {1, 2, 4, 8 | 16}
    w = walsh((1-sign(tri_sum, x))//2 for x in range(32))
    assert w[0] == 16 and w[7] == -8
    print("Tri-Sum-And density drops from 1/2 to 1/4 on the specified triple.")
    for n in range(4, 11):
        quads = [a for a in range(1 << n) if a.bit_count() <= 2]
        cubics = [a for a in range(1 << n) if a.bit_count() <= 3]
        for _ in range(24):
            p = {a for a in quads if rng.randrange(2)}
            assert quadratic_sum(p,n) == sum(sign(p,x) for x in range(1 << n))
        for _ in range(4):
            p = {a for a in cubics if rng.randrange(2)}
            cubic_selector(p,n,True)
    print("Verified 168 quadratic sums and 28 grouped spectra by enumeration.")
    for n in [15, 31, 63, 127]:
        tags(n)
    print("All triple labels are distinct at 15, 31, 63 and 127 bits.")
    n = 31
    p = {sum(1 << i for i in rng.sample(range(n),3)) for _ in range(64)}
    T, mass = cubic_selector(p,n)
    print(f"Selected triple {T} at {n} bits with mass {mass:.9g} without enumeration.")
    # Four blocks of two bits. Over GF(4) use Tr(a*b*x*y), where
    # Tr(1) = 0 and Tr(t) = Tr(t+1) = 1.
    def prod(a, b):
        ans = 0
        for _ in range(2):
            if b & 1:
                ans ^= a
            a = (a << 1) ^ (7 if a & 2 else 0)
            b >>= 1
        return ans
    q = set()
    for i in range(16):
        z, mask = 1, 0
        for j in range(4):
            k = (i >> j) & 1
            z = prod(z, 1 << k)
            mask |= 1 << (2*j+k)
        if z & 2:
            q.add(mask)
    vals = [sign(q,x) for x in range(256)]
    corr = 0
    for u in range(4):
        for v in range(0,16,4):
            total = quadratic_sum(diff(diff(q,u),v),8)
            assert total == sum(vals[x]*vals[x^u]*vals[x^v]*vals[x^u^v] for x in range(256))
            assert total == (64 if u and v else 256)
            corr += total
    assert max(map(abs,walsh(vals)))**4 * 16 <= corr * 256**3
    print("Verified 16 second differences and all 256 parities for the GF(4) quartic.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    finite_checks()
