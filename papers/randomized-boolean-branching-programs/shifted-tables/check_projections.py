"""Exact finite checks for the cubic projections in consensus.tex.

Run with Python 3.10+ and assertions enabled, from the shifted-tables folder.
No numerical tolerance or random sampling is used.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, prod

from check_square import fwht, mul, trace


def power(x, exponent, mod):
    out = 1
    while exponent:
        if exponent & 1:
            out = mul(out, x, mod)
        x = mul(x, x, mod)
        exponent >>= 1
    return out


def all_characters():
    """Compare the coefficient of z^4 with full derivative sums."""
    count = 0
    for mod in (7, 11, 19, 37, 67):
        degree = mod.bit_length() - 1
        q = 1 << degree
        field = range(q)
        seventh = [power(x, 7, mod) for x in field]
        assert (len(set(seventh)) == q) == (degree % 3 != 0)
        if degree % 3:
            inverse = pow(7, -1, q - 1)
            assert all(power(seventh[x], inverse, mod) == x for x in field)
        sq = [mul(x, x, mod) for x in field]
        fourth = [sq[sq[x]] for x in field]
        tr = [trace(x, mod) for x in field]
        rows = [[mul(x, y, mod) for y in field] for x in field]
        for lam in range(1, q):
            g = [1 - 2*tr[rows[lam][v]] for v in seventh]
            assert max(map(abs, fwht(g)))**2 <= 36*q
            for h in field:
                dh = [g[x]*g[x ^ h] for x in field]
                roots = 0
                for k in field:
                    a = rows[h][sq[k]] ^ rows[sq[h]][k]
                    b = rows[h][fourth[k]] ^ rows[fourth[h]][k]
                    c = rows[sq[h]][fourth[k]] ^ rows[fourth[h]][sq[k]]
                    coeff = rows[lam][a] ^ sq[rows[lam][b]] ^ fourth[rows[lam][c]]
                    dd = [dh[x]*dh[x ^ k] for x in field]
                    assert abs(sum(dd)) == q * (coeff == 0)
                    assert all(dd[0]*dd[z] == 1-2*tr[rows[coeff][fourth[z]]]
                               for z in field)
                    roots += coeff == 0
                    count += 1
                assert h == 0 or roots <= 16
    print(f"Checked {count:,} weighted second differences and their linear parts in five fields.")


def joint_and_fibres():
    """Enumerate degree-two Shamir polynomials over GF(8) and GF(16).

    Use either the full index or a projection dropping the last bit.
    Compare Walsh inversion, joint variation and each conditional law
    with integer histograms and exact L2 bounds under the product law.
    """
    profiles = fibres = observations = nonzero = 0
    for n, mod, dropmod in [(3, 11, 7), (4, 19, 11)]:
        q, b = 1 << n, 5
        points = list(range(1, b+1))
        rows = [tuple(mul(z, a ^ mul(z, c, mod), mod) for z in points)
                for a, c in product(range(q), repeat=2)]
        for i, j in combinations(range(b), 2):
            assert len({(row[i], row[j]) for row in rows}) == q*q
        for biased in (False, True):
            ones = [i+1 if biased else q//2 for i in range(b)]
            # Every table is a bit-valued function of a permuted field element.
            tables = [[int((mul(i+1, x, mod) ^ i) < ones[i]) for x in range(q)]
                      for i in range(b)]
            rho = [F(prod(ones[i] if z >> i & 1 else q-ones[i]
                          for i in range(b)), q**b) for z in range(1 << b)]
            assert sum(rho) == 1
            by_x = []
            for x in range(q):
                hist = Counter(sum(tables[i][x ^ w] << i for i, w in enumerate(row))
                               for row in rows)
                observations += len(rows)
                by_x.append(hist)
            for submod in (mod, dropmod):
                k = submod.bit_length() - 1
                for bits in range(1, k+1):
                    size = 1 << bits
                    # A triangular linear change of coordinates, then truncation.
                    labels = [power(x % (1 << k), 7, submod) for x in range(q)]
                    labels = [(v ^ (v >> 1)) % size for v in labels]
                    joint = [[sum(hist[z] for x, hist in enumerate(by_x) if labels[x] == a)
                              for a in range(size)] for z in range(1 << b)]
                    total = q**3
                    assert sum(map(sum, joint)) == total
                    trans = [fwht(row) for row in joint]
                    assert all(fwht(spectrum) == [size*v for v in row]
                               for row, spectrum in zip(joint, trans))
                    energy = sum(F(sum(v*v for v in spectrum[1:]), total**2)/p
                                 for p, spectrum in zip(rho, trans))
                    distances = [F(sum(abs(size*row[a]-sum(row)) for row in joint),
                                   2*total) for a in range(size)]
                    tv = sum(distances) / size
                    assert 4*tv**2 <= energy
                    nonzero += tv != 0
                    profiles += 1
                    if k % 3 != 0:
                        assert all(labels.count(a)*size == q for a in range(size))
                        for a, distance in enumerate(distances):
                            conditional = [F(row[a]*size, total) for row in joint]
                            assert sum(conditional) == 1
                            assert distance == sum(abs(v-F(sum(row), total))
                                                   for v, row in zip(conditional, joint))/2
                            assert 4*distance**2 <= (size-1)*energy
                            fibres += 1
    assert 0 < nonzero <= profiles
    print(f"Checked {profiles} joint laws ({nonzero} nonzero distances) and "
          f"{fibres} uniform fibres from {observations:,} index-seed pairs.")


def truncation():
    """Match the t-wise moments with product moments, then test a large B."""
    tested = 0
    for m in (1, 2):
        t = 2*m
        b = t + 1
        for x in range(4):
            beta = [F(1, 2) * (-1)**i for i in range(b)]

            def moment(y):
                return sum(mu*(1-2*int(v == i % 4)-mu)
                           for i, (mu, v) in enumerate(zip(beta, y)))**t

            def shifts(row):
                last = 0
                for v in row:
                    last ^= v
                return tuple(v ^ x for v in (*row, last))

            actual = sum(moment(shifts(row)) for row in product(range(4), repeat=t))
            uniform = sum(moment(row) for row in product(range(4), repeat=b))
            assert 4*actual == uniform
            tested += 1
    # Sum over the binomial count of positive signs instead of all 2^b vectors.
    for m in range(1, 6):
        b = 64*m
        beta = F(3, 4)
        B = b*beta**2
        assert B > 32*m
        moment = F(0)
        bad = F(0)
        mass = F(1, 8**b)
        for k in range(b+1):
            # mass = binom(b,k) * (7/8)^k * (1/8)^(b-k)
            value = (2*k-b)*beta
            moment += mass*(value-B)**(2*m)
            if value < B/2:
                bad += mass
            mass *= F(7*(b-k), k+1)
        assert 0 < bad <= moment/(B/2)**(2*m) <= 2*(8*m/B)**m <= F(2, 4**m)
        assert moment <= 2*(2*B)**m*factorial(m)
    print(f"Matched {tested} conditional moments and verified five high-bias tail bounds.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    all_characters()
    joint_and_fibres()
    truncation()
