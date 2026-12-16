#!/usr/bin/env python3
"""Deterministic orbit construction and finite checks for the FischPoly supplement.

Run with Python 3.10+ and assertions enabled, next to check_fischpoly.py.
All matrix rows are generated on demand. The finite checks do not prove the
character estimates, Linnik's theorem or the asymptotic reduction.
"""
from dataclasses import dataclass
from itertools import product
from math import isqrt

from check_fischpoly import factors, generator, irreducible, mul, plus, value


def bit(x, p):
    assert x % p
    return int(pow(x, (p - 1) // 2, p) != 1)


def trit(x, p, omega):
    assert x % p
    return (1, omega, omega * omega % p).index(pow(x, (p - 1) // 3, p))


def mask(bits):
    return sum(int(b) << i for i, b in enumerate(bits))


def independent(basis, x):
    """Return a new pivot without changing the existing binary row space."""
    while x and x.bit_length() in basis:
        x ^= basis[x.bit_length()]
    return x


def solve(rows, rhs, modulus):
    n = len(rows)
    a = [list(row) + [y] for row, y in zip(rows, rhs, strict=True)]
    assert all(len(row) == n + 1 for row in a)
    for i in range(n):
        k = next(k for k in range(i, n) if a[k][i])
        a[i], a[k] = a[k], a[i]
        inv = pow(a[i][i], -1, modulus)
        a[i] = [x * inv % modulus for x in a[i]]
        for k in range(n):
            if k != i and a[k][i]:
                c = a[k][i]
                a[k] = [(x - c*y) % modulus for x, y in zip(a[k], a[i])]
    return [row[-1] for row in a]


def multiply(fs, p):
    f = [1]
    for g in fs:
        f = mul(f, g, p)
    return f


@dataclass
class Instance:
    p: int
    d: int
    v: int
    clauses: tuple
    roots: list
    powers: list
    slack: list
    controls: list
    data: list
    polynomial: list

    def kinds(self):
        rows = {0: "anchor"}
        rows.update(dict.fromkeys(self.roots, "root"))
        rows.update(dict.fromkeys(self.controls, "control"))
        rows.update(dict.fromkeys(self.data, "clause"))
        assert len(rows) == 1 + len(self.roots) + len(self.controls) + len(self.data)
        return rows

    def parts(self):
        return [([1, -pow(a, -1, self.p) % self.p], e)
                for a, e in zip(self.roots, self.powers)] + [(s, 1) for s in self.slack]


def compile_nae(p, d, v, clauses):
    """Signed variable numbers start at 1. Each triple must be nonconstant.

    Small experimental primes are allowed. The searches fail if their actual
    rank conditions are not met. The note gives a sufficient large-prime range.
    """
    assert v >= 1 and len(clauses) <= d and d >= 3 and list(factors(d)) == [3]
    assert (p - 1) % (4*d) == 0
    assert all(len(c) == 3 and all(1 <= abs(i) <= v for i in c) for c in clauses)
    z = pow(generator(p), (p - 1) // d, p)
    omega = pow(z, d // 3, p)
    mu = [pow(z, j, p) for j in range(d)]
    size = v*d

    def orbit(x):
        return [x*y % p for y in mu]

    # Invert the cyclic convolution over F_3 separately for each variable.
    roots, powers = [], []
    excluded = set(mu)
    for a in range(1, p):
        if a in excluded or not trit(1 - pow(a, -d, p), p, omega):
            continue
        i = len(roots) // d + 1
        block = orbit(a)
        mat = [[trit(1 - y*pow(b, -1, p), p, omega) for b in block] for y in mu]
        rhs = [(c.count(i) - c.count(-i)) % 3 for c in clauses]
        es = solve(mat, rhs + [0]*(d-len(rhs)), 3)
        roots += block
        powers += [(3, 1, 5)[e] for e in es]
        excluded.update(block)
        if len(roots) == size:
            break
    assert len(roots) == size

    # Start with v independent columns on the root representatives.
    slack, columns = [], {}
    for u in range(2, p):
        if trit(u, p, omega) != 1 or trit(1-u, p, omega):
            continue
        col = mask(bit(1 - u*pow(a, d, p), p) for a in roots[::d])
        pivot = independent(columns, col)
        if pivot:
            columns[pivot.bit_length()] = pivot
        elif len(columns) < v:
            continue
        slack.append([1] + [0]*(d-1) + [(-u) % p])
        if len(slack) == size:
            break
    assert len(slack) == size and len(columns) == v

    def b_row(x):
        return mask(bit(value(s, x, p), p) for s in slack)

    def l_row(x):
        return mask(bit(1 - x*pow(a, -1, p), p) for a in roots)

    bs, differences, controls = {}, {}, []
    for a in roots[::d]:
        pivot = independent(bs, b_row(a))
        assert pivot
        bs[pivot.bit_length()] = pivot
    for x in range(1, p):
        if x in excluded:
            continue
        b, ell = b_row(x), l_row(x)
        if (b.bit_count() + ell.bit_count()) % 2:
            continue
        delta = independent(differences, ell ^ l_row(z*x % p))
        pivot = independent(bs, b)
        if delta and pivot:
            differences[delta.bit_length()] = delta
            bs[pivot.bit_length()] = pivot
            controls += orbit(x)
            excluded.update(orbit(x))
            if len(bs) == size:
                break
    assert len(differences) == size-v and len(bs) == size
    linear = [[1, -pow(a, -1, p) % p] for a, e in zip(roots, powers) for _ in range(e)]
    polynomial = multiply(linear + slack, p)
    return Instance(p, d, v, tuple(clauses), roots, powers, slack, controls,
                    mu[:len(clauses)], polynomial)


def balanced_matrix(inst):
    """Return a membership oracle, using only two templates for ordinary rows."""
    p = inst.p
    k = (p+3)//4
    special = inst.kinds()
    squares = {i*i % p for i in range(p)}
    fourths = {i*i % p for i in squares if i}
    cubes = {i**3 % p for i in range(1, p)}
    g = generator(p)
    full = {c: {y for y in squares if (y+c) % p in squares} for c in (1, g)}
    assert len(full[1]) == k and len(full[g]) == k-1
    fillers = [next(y for y in range(p) if (y in squares) == bool(j)
                    and ((y+g) % p in squares) != bool(j)) for j in (0, 1)]
    inv4 = pow(4, -1, p)
    tests, scales = {}, {}
    failures = [0, 0]
    turn = 0
    for x in range(p):
        c = value(inst.polynomial, x, p)
        if x not in special:
            assert c
            # y = scale * template_symbol, with scale a nonzero square.
            key = 1 if c in squares else g
            scale = c*pow(key, -1, p) % p
            assert scale in squares
            extra = None
            if key == g:
                extra = fillers[turn]
                failures[turn] += 1
                turn ^= 1
            scales[x] = (pow(scale, -1, p), key, extra)
            continue
        if special[x] == "anchor":
            assert c == 1
            keep = {0}
        elif special[x] == "root":
            assert c == 0
            keep = {y*inv4 % p for y in fourths}
        else:
            assert c
            keep = set()
            for u in range(1, p):
                w = c*pow(u, -1, p) % p
                if special[x] == "control":
                    ok = u in squares and w in squares
                else:
                    ok = u*pow(w, -1, p) % p not in cubes
                if ok:
                    keep.add((u-w)**2 * inv4 % p)
        assert len(keep) <= k
        assert all(y in squares and (y+c) % p in squares for y in keep)
        for y in range(p):
            if len(keep) == k:
                break
            if y not in squares or (y+c) % p not in squares:
                keep.add(y)
        assert len(keep) == k
        tests[x] = keep
        failures[0] += any(y not in squares for y in keep)
        failures[1] += any((y+c) % p not in squares for y in keep)
    assert len(tests) + len(scales) == p

    def accepts(x, y):
        if x in tests:
            return y in tests[x]
        inv, key, extra = scales[x]
        a = inv*y % p
        return a in full[key] or a == extra

    return accepts, failures


def satisfies(bits, clauses):
    def literal(i):
        return bits[abs(i)-1] ^ int(i < 0)
    return all(len({literal(i) for i in c}) == 2 for c in clauses)


def factor_pair(inst, b, s):
    p, d = inst.p, inst.d
    choices = [x for x in b for _ in range(d)] + list(s)
    groups = [[], []]
    for (f, e), pick in zip(inst.parts(), choices, strict=True):
        groups[pick].extend([f]*e)
    u, w = [multiply(group, p) for group in groups]
    assert mul(u, w, p) == inst.polynomial
    return u, w


def witness(u, w, p):
    diff = plus(u, w, p, -1)
    return [c*pow(4, -1, p) % p for c in mul(diff, diff, p)]


def exhaustive(inst):
    """Try every normalized divisor, including every interior multiplicity.

    The character margins are checked on these exact lists. They ensure all
    possible polynomial witnesses are covered by the divisor enumeration.
    """
    p = inst.p
    t = 2*len(inst.polynomial) - 1
    accepts, failures = balanced_matrix(inst)
    margin = p - 2*max(failures) - (t-1)
    assert margin > 0 and margin**2 > (t-2)**2*p
    parts = inst.parts()
    assert all(irreducible(f, p) for f in inst.slack)
    # Precompute both sides of each possible split at every special point.
    tables = {}
    for x in inst.kinds():
        tables[x] = [[(pow(a, k, p), pow(a, e-k, p)) for k in range(e+1)]
                     for f, e in parts for a in [value(f, x, p)]]
    survivors = {}
    count = 0
    inv4 = pow(4, -1, p)
    for ks in product(*(range(e+1) for _, e in parts)):
        count += 1
        for x, table in tables.items():
            u, w = 1, 1
            for row, k in zip(table, ks):
                a, c = row[k]
                u, w = u*a % p, w*c % p
            if not accepts(x, (u-w)**2 * inv4 % p):
                break
        else:
            assert all(k == 0 or k == e for k, (_, e) in zip(ks, parts))
            picks = [int(k > 0) for k in ks]
            n = len(inst.roots)
            b = tuple(picks[:n:inst.d])
            assert picks[:n] == [x for x in b for _ in range(inst.d)]
            assert b not in survivors
            f = witness(*factor_pair(inst, b, picks[n:]), p)
            assert len(f) <= t and all(accepts(x, value(f, x, p)) for x in range(p))
            survivors[b] = tuple(f)
    expected = {b for b in product((0, 1), repeat=inst.v) if satisfies(b, inst.clauses)}
    assert survivors.keys() == expected
    assert len(set(survivors.values()))*2 == len(expected)
    print(f"p={p}, t={t}, row weight={(p+3)//4}, exceptions={failures}, "
          f"{count:,} divisors, polynomial witnesses={len(expected)//2}")
    return set(survivors.values())


def valid_parameters(m):
    """Select the largest feasible power of three and break ties by least p."""
    lo, hi = isqrt(2**(m-2)-1) + 1, isqrt(2**(m-1)-1)
    d = 1
    while (3*d)**16 <= hi:
        d *= 3
    while d >= 3:
        start = max(lo, d**16)
        for p in range(start + (1-start) % (4*d), hi+1, 4*d):
            if list(factors(p)) != [p]:
                continue
            t = 1
            while 64*(t+1)**2*(t+1).bit_length() < p:
                t += 1
            assert 64*t*t*t.bit_length() < p <= 128*t*t*t.bit_length()
            assert 2**(m-2) <= p*p < 2**(m-1) and t >= 6*d**3
            return p, d, t
        d //= 3
    raise ValueError("No admissible prime at this length")


def check_code(inst):
    """Decode every block assignment via the slack system, including rejects."""
    p, d, v = inst.p, inst.d, inst.v
    size = d*v
    assert all(irreducible(f, p) for f in inst.slack)
    coords = inst.roots[::d] + inst.controls[::d]
    matrix = [[bit(value(f, x, p), p) for f in inst.slack] for x in coords]
    # The quadratic signs of whole blocks use X^d independently of multiplicity.
    signs = [[bit(1-pow(x, d, p)*pow(a, -d, p), p) if x != a else 0
              for a in inst.roots[::d]] for x in coords]
    inputs = list(product((0, 1), repeat=v))
    accepted = set()
    for b in inputs:
        rhs = [sum(y*(u ^ (b[i] if i < v else 0)) for u, y in zip(b, row)) % 2
               for i, row in enumerate(signs)]
        # For a root whose block lies on U, test the complementary side V.
        for i in range(v):
            rhs[i] ^= b[i]*(sum(matrix[i]) % 2)
        slack = solve(matrix, rhs, 2)
        u, w = factor_pair(inst, b, slack)
        assert value(u, 0, p) == value(w, 0, p) == 1
        for x in inst.roots:
            a, c = value(u, x, p), value(w, x, p)
            assert bool(a) != bool(c) and not bit(a or c, p)
        for x in inst.controls:
            assert not bit(value(u, x, p), p) and not bit(value(w, x, p), p)
        tests = []
        for x, clause in zip(inst.data, inst.clauses, strict=True):
            ratio = value(u, x, p)*pow(value(w, x, p), -1, p) % p
            tests.append(pow(ratio, (p-1)//3, p) != 1)
            assert tests[-1] == satisfies(b, [clause])
        if all(tests):
            f = tuple(witness(u, w, p))
            accepted.add(f)
    assert 2*len(accepted) == sum(satisfies(b, inst.clauses) for b in inputs)
    print(f"p={p}, D={d}, degree={len(inst.polynomial)-1}, "
          f"ranks={size-v}/{size}, assignments={len(inputs)}, witnesses={len(accepted)}")


def check_fixed_rate(inst, witnesses):
    """Use all cubes and the special rows at rate 2/3, without list filling."""
    p = inst.p
    m = (p-1)//3
    target, t = 2*m, 2*len(inst.polynomial)-1
    assert (3*(t-1)+1)**2 < p and witnesses
    # All noncubes are simple roots of 1 + X^m + X^(2m).
    # Spare t of them, including all noncube special points.
    noncubes = {x for x in range(1, p) if pow(x, m, p) != 1}
    special = set(inst.kinds())
    spare = noncubes & special
    assert len(spare) <= t
    spare.update(sorted(noncubes - spare)[:t-len(spare)])
    zeros = noncubes - spare
    assert len(zeros) == target-t and not zeros & special
    all_roots = [0]*(target+1)
    all_roots[0] = all_roots[m] = all_roots[-1] = 1
    j = all_roots.copy()
    for x in sorted(spare):
        for i in range(len(j)-1, 0, -1):
            j[i-1] = (j[i-1] + x*j[i]) % p
        assert j.pop(0) == 0
    removed = multiply([[(-x) % p, 1] for x in sorted(spare)], p)
    assert mul(j, removed, p) == all_roots and len(j)-1 == len(zeros)
    for f in witnesses:
        padded = mul(j, f, p)
        assert len(padded) <= target
        for x in special:
            a = value(j, x, p)
            assert a and value(padded, x, p)*pow(a, -1, p) % p == value(f, x, p)
    print(f"Rate 2/3, target={target}, forced zeros={len(zeros):,}, "
          f"special points={len(special)}")


def check_gate():
    # r=0, z=a OR b. Flipping all four variables preserves every NAE test.
    gate = [(1, 2, -3), (-1, 3, 4), (-2, 3, 4)]
    for a, b, z, r in product((0, 1), repeat=4):
        assert satisfies((a, b, z, r), gate) == ((z ^ r) == ((a ^ r) | (b ^ r)))
        assert satisfies((a, b, z, r), [(4, 4, 3)]) == (z != r)
    return gate


if __name__ == "__main__":
    gate = check_gate()
    for clauses in ([(1, 1, 2), (-2, 1, -1)], [(1, 1, 2), (1, 1, -2)]):
        example = compile_nae(65521, 3, 2, clauses)
        polys = exhaustive(example)
        if polys:
            # Pin the numbers in the worked example on pages 3-5.
            assert example.roots[::3] == [2, 3] and example.powers == [3, 1, 1, 1, 5, 3]
            assert example.controls[::3] == [6, 13, 15, 28]
            assert [(-s[-1]) % example.p for s in example.slack] == [21, 40, 48, 51, 56, 61]
            u, w = factor_pair(example, [0, 1], [1, 1, 0, 1, 0, 0])
            f = witness(u, w, example.p)
            assert polys == {tuple(f)} and len(f) == 37
            assert [value(f, x, example.p) for x in example.data] == [29244, 12243]
            check_fixed_rate(example, polys)
    check_code(compile_nae(1009, 9, 4, gate + [(4, 4, 3)]))
    p, d, t = valid_parameters(52)
    print(f"FischPoly parameters m=52, p={p}, D={d}, t={t}")
    large = compile_nae(p, d, 3, [(1, 2, -3), (-1, 3, 2), (-2, 3, 1)])
    assert 2*(len(large.polynomial)-1) < t
    check_code(large)
    print("All orbit checks passed.")
