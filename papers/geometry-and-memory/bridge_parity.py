"""Exact conditional parity and posterior checks for one honest frame.

Python 3.10+, standard library. Run with assertions enabled. A set bit means
the sign -1. At every vertex, g and u are independent fair signs. On i -> j
the report is (D, B), with D = g_i g_j and conditionally independent B signs.
Their means are eta g_i u_i u_j, or eta (g_i + g_j) u_i u_j / 2 in the
symmetric variant. Integer weights or fractions are used throughout.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, prod


def bit(x, i):
    return (x >> i) & 1


def sign(b):
    return 1 - 2 * b


def cut(x, edges):
    """Word of pair differences of a vertex labelling."""
    return sum((bit(x, i) ^ bit(x, j)) << e for e, (i, j) in enumerate(edges))


def tails(x, edges):
    return sum(bit(x, i) << e for e, (i, _) in enumerate(edges))


def relatives(n, edges, d):
    """Decode g_i g_0 from the observed D word alone."""
    r = {0: 0}
    while len(r) < n:
        before = len(r)
        for e, (i, j) in enumerate(edges):
            if i in r:
                r[j] = r[i] ^ bit(d, e)
            elif j in r:
                r[i] = r[j] ^ bit(d, e)
        assert len(r) > before
    word = sum(r[i] << i for i in range(n))
    assert cut(word, edges) == d
    return word


def noise_weights(m, eta, inactive=0):
    """Numerators for every B error pattern, denominator (2*eta.denominator)^m."""
    a, d = eta.numerator, eta.denominator
    return [prod(d if bit(inactive, e) else d + sign(bit(z, e)) * a
                 for e in range(m)) for z in range(1 << m)]


def cycles(eta):
    """Integrate all u by enumeration, then check every orientation, g and B."""
    a, d = eta.numerator, eta.denominator
    total = 0
    print(f"Simple cycles, directed channel, all edge orientations, eta = {eta}")
    print("Length  Orientations  Conditional word probabilities  Root signal")
    for n in range(3, 8):
        size = 1 << n
        base = tuple((i, (i + 1) % n) for i in range(n))
        differences = [cut(x, base) for x in range(size)]
        rel = {z: relatives(n, base, z) for z in set(differences)}
        assert len(rel) == size // 2
        # Direct likelihood sum over all 2^n latent u assignments. Reversing
        # an edge changes only its g factor, so this table serves every order.
        weights = noise_weights(n, eta)
        summed = [sum(weights[b ^ u_cut] for u_cut in differences)
                  for b in range(size)]
        assert sum(summed) == size * (2*d)**n
        parity = [sign(b.bit_count() % 2) for b in range(size)]
        checked = 0
        for mask in range(size):
            edges = tuple((j, i) if bit(mask, e) else (i, j)
                          for e, (i, j) in enumerate(base))
            for g, z in enumerate(differences):
                root = sign(bit(g, 0))
                source = tails(g, edges)
                align = tails(rel[z], edges)
                # Conditional on D and g_0, the entire g assignment is fixed.
                # Multiply B_e by the recovered g_tail(e) g_0 before taking parity.
                term = size * a**n * root**n
                constant = size * d**n
                for b in range(size):
                    observed = summed[b ^ source]
                    assert observed == constant + term * parity[b ^ align]
                checked += size
        signal = str(eta**n) if n % 2 else "0"
        print(f"{n:6}  {size:12}  {checked:30,}  {signal:>11}")
        total += checked
    print(f"All 248 orientations and {total:,} conditional word probabilities agree.")


def chain(eta, symmetric):
    """Compare exact endpoint posteriors to two aligned triangle products.

    The bridge is edge 3. Vertices 0 and 5 are the outside endpoints.
    No factorization into triangle hints is used to generate the data.
    """
    edges = ((0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (4, 5), (3, 5))
    n, m = 6, len(edges)
    a, d = eta.numerator, eta.denominator
    tables = {}
    u_cuts = [cut(u, edges) for u in range(1 << n)]
    joint = {}
    for g in range(1 << n):
        z, source = cut(g, edges), tails(g, edges)
        inactive = z if symmetric else 0
        if inactive not in tables:
            tables[inactive] = noise_weights(m, eta, inactive)
        weights = tables[inactive]
        # Rows retain g_0, g_5, u_0, u_5, in that bit order, for each (D, B).
        rows = joint.setdefault(z, [[0] * 16 for _ in range(1 << m)])
        for u, u_cut in enumerate(u_cuts):
            state = bit(g, 0) + 2*bit(g, 5) + 4*bit(u, 0) + 8*bit(u, 5)
            predicted = source ^ u_cut
            for b, row in enumerate(rows):
                row[state] += weights[b ^ predicted]
    denominator = 4**n * (2*d)**m
    assert len(joint) == 1 << (n - 1)
    assert sum(sum(row) for rows in joint.values() for row in rows) == denominator

    posterior = {}
    hint_law = Counter()
    checked = 0
    for z, rows in joint.items():
        r = relatives(n, edges, z)
        assert sum(map(sum, rows)) * len(joint) == denominator
        for b, row in enumerate(rows):
            aligned = b ^ tails(r, edges)
            # In the symmetric channel a triangle with any unequal endpoints
            # gives an erasure. In either variant the bridge B is unused.
            hints = tuple(0 if symmetric and (z & mask) else
                          sign((aligned & mask).bit_count() % 2)
                          for mask in (0b0000111, 0b1110000))
            likelihood = [prod(d**3 + sign(root) * h * a**3 for h in hints)
                          for root in (0, 1)]
            norm = sum(likelihood)
            mass = sum(row)
            assert mass > 0
            for root in (0, 1):
                end = root ^ bit(r, 5)
                given_root = sum(row[root::2])
                # Full conditional likelihood of B, including its normalizer.
                assert given_root == (1 << n) * d * likelihood[root]
                assert given_root * norm == mass * likelihood[root]
                hint_law[root, hints] += given_root
                assert sum(row[root + 2*end::4]) == given_root
                # Each endpoint u is individually uniform conditional on g_0
                # and the reports. Their joint posterior need not be uniform.
                for u_bit in (2, 3):
                    left = sum(w for j, w in enumerate(row)
                               if bit(j, 0) == root and bit(j, u_bit) == 0)
                    assert 2 * left == given_root
            p = F(sum(row[0::2]), mass)
            assert posterior.setdefault(hints, p) == p
            checked += 1

    # Check independence of the two aligned hints conditional on the root.
    active = F(1, 4) if symmetric else F(1)
    for root in (0, 1):
        for hints in product((-1, 0, 1), repeat=2):
            expected = prod(active * (1 + sign(root)*h*eta**3) / 2 if h else
                            1 - active for h in hints)
            assert F(2 * hint_law[root, hints], denominator) == expected
    assert checked == 4096 and len(posterior) == (9 if symmetric else 4)
    name = "Symmetric" if symmetric else "Directed"
    print(f"{name:9} eta = {str(eta):>3}   {checked:,} words   "
          f"{len(posterior)} hint pairs   P(g_0 = +1 | ++) = {posterior[1, 1]}")


def majority(eta, symmetric):
    """Exhaustively sum every hint word, counting a tie as half an error."""
    active = F(1, 4) if symmetric else F(1)
    success = (1 + eta**3) / 2
    pmf = {-1: active*(1-success), 1: active*success}
    if symmetric:
        pmf[0] = 1 - active
    errors = []
    for m in (1, 3, 5, 7):
        wrong = F(0)
        for hints in product(pmf, repeat=m):
            plus = prod(pmf[h] for h in hints)
            minus = prod(pmf[-h] for h in hints)
            assert (plus > minus) == (sum(hints) > 0)
            assert (plus == minus) == (sum(hints) == 0)
            wrong += plus * (2 if sum(hints) < 0 else int(sum(hints) == 0))
        expected = F(0)
        for k in range(m+1):
            available = comb(m, k) * active**k * (1-active)**(m-k)
            for j in range(k//2 + 1):
                tie_factor = F(1, 2) if 2*j == k else 1
                expected += (available * comb(k, j) * success**j *
                             (1-success)**(k-j) * tie_factor)
        assert wrong/2 == expected
        errors.append(expected)
    assert all(x > y for x, y in zip(errors, errors[1:]))
    name = "Symmetric" if symmetric else "Directed"
    print(f"{name:9} " + "  ".join(str(x) for x in errors))


if __name__ == "__main__":
    cycles(F(1, 2))
    print("Full two-triangle chain with one bridge. Both endpoint posteriors checked.")
    for variant in (False, True):
        for signal in (F(0), F(1, 2), F(2, 3)):
            chain(signal, variant)
    print("Exact majority errors for 1, 3, 5 and 7 triangles, eta = 1/2")
    for variant in (False, True):
        majority(F(1, 2), variant)
    print("All checks passed.")
