#!/usr/bin/env python3
"""Finite verification for The NP-completeness of Andreev's problem.
Python 3.10+, standard library. Run without -O. No downloads or input files.
The large examples verify the algebraic data, never allocating a p by p matrix.
"""
from functools import cache
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("Run without -O to enable all the checks.")


# Factor lists are hints for two large examples and their Lucas certificates.
HINTS = {
    1853020188851977: (2, 3, 17, 504635127683),
    79766443076872509864793: (2, 3, 7219, 51155158376347723),
    504635127683: (2, 7, 36045366263),
    51155158376347723: (2, 3, 139, 1471, 4633062947),
}


@cache
def generator(p):
    """Certify p prime by exhibiting a unit of order p-1."""
    if p == 2:
        return 1
    assert p > 2
    n = p - 1
    if p in HINTS:
        factors = HINTS[p]
        for q in factors:
            assert 1 < q < p and n % q == 0
            generator(q)
            while n % q == 0:
                n //= q
        assert n == 1
    else:
        factors = []
        q = 2
        while q * q <= n:
            if n % q == 0:
                factors.append(q)
                while n % q == 0:
                    n //= q
            q += 1
        if n > 1:
            factors.append(n)
    for a in range(2, p):
        if pow(a, p - 1, p) == 1 and all(pow(a, (p - 1)//q, p) != 1 for q in factors):
            return a
    raise ValueError(f"No unit of order {p-1}")


def rank(rows):
    basis = {}
    for r in rows:
        while r:
            k = r.bit_length()
            if k not in basis:
                basis[k] = r
                break
            r ^= basis[k]
    return len(basis)


def pack(bits):
    return sum(int(a) << i for i, a in enumerate(bits))


def solve(mat, rhs, modulus):
    n = len(mat)
    rows = [r[:] + [b] for r, b in zip(mat, rhs, strict=True)]
    assert all(len(r) == n + 1 for r in rows)
    for i in range(n):
        k = next(j for j in range(i, n) if rows[j][i])
        rows[k], rows[i] = rows[i], rows[k]
        inv = pow(rows[i][i], -1, modulus)
        rows[i] = [a*inv % modulus for a in rows[i]]
        for j in range(n):
            if j != i:
                c = rows[j][i]
                rows[j] = [(a-c*b) % modulus for a, b in zip(rows[j], rows[i])]
    sol = [r[-1] for r in rows]
    assert all((sum(x*y for x, y in zip(r, sol)) - b) % modulus == 0
               for r, b in zip(mat, rhs))
    return sol


def truth(triple, bits):
    return len({bits[abs(i)-1] ^ int(i < 0) for i in triple}) == 2


def factors_for(p, d, v, clauses):
    g = generator(p)
    assert (p-1) % (4*d) == 0 and d >= max(3, len(clauses))
    m = d
    while m % 3 == 0:
        m //= 3
    assert m == 1
    z = pow(g, (p-1)//d, p)
    omega = pow(g, (p-1)//3, p)
    mu = [pow(z, j, p) for j in range(d)]
    assert len(set(mu)) == d

    def orbit(a):
        return [a*t % p for t in mu]

    def bit(y):
        return {1: 0, p-1: 1}[pow(y, (p-1)//2, p)]

    def trit(y):
        return (1, omega, omega**2 % p).index(pow(y, (p-1)//3, p))

    used = set(mu) | {0}
    bases, roots, exps = [], [], []
    for a in range(2, p):
        if a in used or trit(1 - pow(a, -d, p)) == 0:
            continue
        block = orbit(a)
        mat = [[trit(1 - x*pow(b, -1, p)) for b in block] for x in mu]
        i = len(bases) + 1
        rhs = [(c.count(i)-c.count(-i)) % 3 for c in clauses] + [0]*(d-len(clauses))
        exps.extend((3, 1, 5)[r] for r in solve(mat, rhs, 3))
        bases.append(a)
        roots.extend(block)
        used.update(block)
        if i == v:
            break
    assert len(bases) == v

    aux, cols = [], []
    for u in range(2, p):
        if trit(u) != 1 or trit(1-u) != 0:
            continue
        c = pack(bit(1 - u*pow(a, d, p)) for a in bases)
        if len(cols) < v and rank(cols + [c]) == len(cols):
            continue
        aux.append(u)
        cols.append(c)
        if len(aux) == 2*v:
            break
    assert rank(cols) == v and len(aux) == 2*v
    # Frobenius multiplier of a root of 1-uX^d has order exactly d.
    for u in aux:
        r = pow(u, -(p-1)//d, p)
        assert pow(r, d, p) == 1 and pow(r, d//3, p) != 1

    # Store every irreducible factor as (degree, coefficient, multiplicity)
    # encoding (1 - coefficient * X^degree)^multiplicity.
    fs = [(1, pow(a, -1, p), e) for a, e in zip(roots, exps)]
    fs += [(d, u, 1) for u in aux]

    def row(x):
        return [bit(1 - u*pow(x, d, p)) for u in aux]

    def linear(x):
        return pack(bit(1-c*x) for _, c, _ in fs[:v*d])

    ctr, diffs, bmat = [], [], [row(x) for x in bases]
    for x in range(1, p):
        if x in used:
            continue
        b = row(x)
        if (linear(x).bit_count() + sum(b)) % 2:
            continue
        if rank(map(pack, bmat+[b])) != len(bmat)+1:
            continue
        ls = [linear(y) for y in orbit(x)]
        new = [a ^ c for a, c in zip(ls, ls[1:] + ls[:1])]
        if rank(diffs + new) != len(ctr)*(d-1) + d-1:
            continue
        diffs.extend(new)
        bmat.append(b)
        ctr.append(x)
        used.update(orbit(x))
        if len(ctr) == v:
            break
    ranks = rank(diffs), rank(map(pack, bmat))
    assert ranks == (v*(d-1), 2*v)
    degree = sum(e*j for j, c, e in fs)
    assert degree <= 7*v*d
    kinds = {0: "anchor"}
    kinds.update(dict.fromkeys(roots, "root"))
    kinds.update(dict.fromkeys((x for a in ctr for x in orbit(a)), "control"))
    kinds.update(dict.fromkeys(mu[:len(clauses)], "clause"))
    assert len(kinds) == 1 + 2*v*d + len(clauses)

    def vals(x):
        return [(1-c*pow(x, j, p)) % p for j, c, e in fs]

    def evaluate(x, split):
        u = w = 1
        for t, k, (_, _, e) in zip(vals(x), split, fs, strict=True):
            u = u*pow(t, k, p) % p
            w = w*pow(t, e-k, p) % p
        return u, w

    def poly(split):
        sides = []
        for reverse in [False, True]:
            a = [1]
            for (j, c, e), k in zip(fs, split, strict=True):
                for _ in range(e-k if reverse else k):
                    a.extend([0]*j)
                    for i in range(len(a)-1, j-1, -1):
                        a[i] = (a[i]-c*a[i-j]) % p
            sides.append(a+[0]*(degree+1-len(a)))
        delta = [(u-w)*pow(2, -1, p) % p for u, w in zip(*sides)]
        f = [0]*(2*degree+1)
        for i, a in enumerate(delta):
            for j, b in enumerate(delta):
                f[i+j] = (f[i+j]+a*b) % p
        while f and not f[-1]:
            f.pop()
        return tuple(f)

    accepted = set()
    for b in product((0, 1), repeat=v):
        rhs = []
        for i, x in enumerate(bases+ctr):
            flip = b[i] if i < v else 0
            val = sum(bit(1 - pow(x*pow(a, -1, p), d, p))*(b[j] ^ flip)
                      for j, a in enumerate(bases) if j != i)
            rhs.append((val + flip*sum(bmat[i])) % 2)
        s = solve(bmat, rhs, 2)
        split = [e*b[j//d] for j, e in enumerate(exps)] + s
        assert evaluate(0, split) == (1, 1)
        for x in roots:
            u, w = evaluate(x, split)
            assert bool(u) != bool(w) and bit(u or w) == 0
        for a in ctr:
            for x in orbit(a):
                u, w = evaluate(x, split)
                assert bit(u) == bit(w) == 0
        for x, clause in zip(mu, clauses):
            u, w = evaluate(x, split)
            assert (trit(u) != trit(w)) == truth(clause, b)
        if all(truth(c, b) for c in clauses):
            f = poly(split)
            if b[-1] == 0:
                assert f not in accepted
                accepted.add(f)
            complement = [e-k for (_, _, e), k in zip(fs, split)]
            assert f == poly(complement)
        if p == 65521 and b == (0, 1) and len(clauses) == 2:
            print("  b=(0,1)", "s=", s, "rows=", [evaluate(x, split) for x in mu[:2]])
    print(f"  g={g}, bases={bases}, aux={aux}, controls={ctr}")
    print(f"  ranks={ranks}, degree={degree}, block assignments={2**v}, witnesses={len(accepted)}")
    if p == 65521:
        print("  multiplicities=", exps, "B=", bmat, "differences=", diffs)
        exhaustive(p, fs, vals, kinds, poly, accepted)
    return len(accepted)


def exhaustive(p, fs, vals, kinds, make_poly, expected):
    """Build the small lists and enumerate all divisors, before assuming agreement."""
    t = 127
    g, k = generator(p), (p+3)//4
    i4 = pow(4, -1, p)
    sq = {a*a % p for a in range(p)}
    fourths = {a*a % p for a in sq if a}
    cubes = {a**3 % p for a in range(1, p)}
    both = {c: {y for y in sq if (y+c) % p in sq} for c in (1, g)}
    assert (len(both[1]), len(both[g])) == (k, k-1)
    extras = [next(y for y in range(p) if (y in sq) == bool(j)
                   and ((y+g) % p in sq) != bool(j)) for j in (0, 1)]
    special, ordinary = {}, {}
    errs = [0, 0]
    turn = 0
    for x in range(p):
        c = prod(pow(t0, e, p) for t0, (_, _, e) in zip(vals(x), fs)) % p
        if x not in kinds:
            assert c
            m = 1 if c in sq else g
            inv = m*pow(c, -1, p) % p
            assert inv in sq
            extra = None
            if m == g:
                extra = extras[turn]
                errs[turn] += 1
                turn ^= 1
            ordinary[x] = inv, m, extra
            continue
        category = kinds[x]
        if category == "anchor":
            assert c == 1
            keep = {0}
        elif category == "root":
            assert c == 0
            keep = {a*i4 % p for a in fourths}
        else:
            assert c
            keep = set()
            for u in range(1, p):
                w = c*pow(u, -1, p) % p
                if category == "control":
                    ok = u in sq and w in sq
                else:
                    ok = u*pow(w, -1, p) % p not in cubes
                if ok:
                    keep.add((u-w)**2*i4 % p)
        assert len(keep) <= k
        assert all(y in sq and (y+c) % p in sq for y in keep)
        initial = keep.copy()
        for y in range(p):
            if len(keep) == k:
                break
            if y not in sq or (y+c) % p not in sq:
                keep.add(y)
        assert len(keep) == k
        assert {y for y in keep if y in sq and (y+c) % p in sq} == initial
        errs[0] += any(y not in sq for y in keep)
        errs[1] += any((y+c) % p not in sq for y in keep)
        special[x] = keep
    margin = p-2*max(errs)-(t-1)
    assert margin > 0 and margin**2 > (t-2)**2*p
    print(f"  t={t}, list size={k}, error budgets={errs}, character lower bound={margin}")

    def check_all(f):
        assert len(f) <= t
        for x in range(p):
            y = 0
            for a in reversed(f):
                y = (y*x+a) % p
            if x in special:
                assert y in special[x]
            else:
                inv, m, extra = ordinary[x]
                y = y*inv % p
                assert y in both[m] or y == extra

    tables = {}
    for x in kinds:
        tables[x] = [[(pow(a, k, p), pow(a, e-k, p)) for k in range(e+1)]
                     for a, (_, _, e) in zip(vals(x), fs)]
    total = 0
    survivors = {}
    for split in product(*(range(e+1) for _, _, e in fs)):
        total += 1
        for x, table in tables.items():
            u, w = 1, 1
            for k, entries in zip(split, table):
                a, b = entries[k]
                u, w = u*a % p, w*b % p
            if (u-w)**2*i4 % p not in special[x]:
                break
        else:
            f = make_poly(split)
            if f not in survivors:
                check_all(f)
                print("  degree f=", len(f)-1, "values at clauses=",
                      [sum(a*pow(x, j, p) for j, a in enumerate(f)) % p
                       for x in kinds if kinds[x] == "clause"])
            survivors[f] = survivors.get(f, 0) + 1
    assert set(survivors) == expected
    assert all(n == 2 for n in survivors.values())
    print(f"  divisors={total}, surviving ordered pairs={sum(survivors.values())}, "
          f"distinct polynomials={len(survivors)}")
    if expected:
        rate_check(p, special, cubes, expected)


def rate_check(p, special, cubes, witnesses):
    """Check Theorem 2 at rate 2/3 using the actual square margin for A."""
    t0, q = 85, 3
    target = 2*p//3
    bound = q*(t0-1)
    assert p-bound > 0 and (p-bound)**2 > (bound-1)**2*p
    # X^(2m)+X^m+1 has as its roots exactly the nonzero noncubes.
    m = (p-1)//3
    noncubes = set(range(1, p)) - cubes
    spared = noncubes.intersection(special)
    assert len(spared) <= t0
    spared.update(sorted(noncubes - spared)[:t0-len(spared)])
    zeros = noncubes - spared
    assert len(zeros) == target-t0 and not zeros.intersection(special)
    assert all(((pow(a, 2*m, p)+pow(a, m, p)+1) % p == 0) == (a in noncubes)
               for a in range(p))
    j = [0]*(2*m+1)
    j[0] = j[m] = j[-1] = 1
    for a in sorted(spared):
        # Descending synthetic division by X-a, with an exact remainder test.
        b = j.pop()
        for i in range(len(j)-1, -1, -1):
            b, j[i] = (j[i] + a*b) % p, b
        assert b == 0
    assert len(j) == len(zeros)+1 and j[-1] == 1

    def evaluate(poly, x):
        y = 0
        for a in reversed(poly):
            y = (y*x+a) % p
        return y

    for f in witnesses:
        assert len(f) <= t0
        product_poly = [0]*(len(f)+len(j)-1)
        for i, a in enumerate(f):
            for k, b in enumerate(j):
                product_poly[i+k] += a*b
        product_poly = [x % p for x in product_poly]
        assert len(product_poly) <= target
        for x in special:
            w = evaluate(j, x)
            assert w and evaluate(product_poly, x) == w*evaluate(f, x) % p
    print(f"  rate 2/3: T={t0}, t'={target}, forced zeros={len(zeros)}, "
          f"special points retained={len(special)}")



def main():
    gate = [(1, 2, -3), (-1, 3, 4), (-2, 3, 4)]
    for bits in product((0, 1), repeat=4):
        a, b, z, r = bits
        assert all(truth(c, bits) for c in gate) == ((z ^ r) == ((a ^ r) | (b ^ r)))
        assert truth((4, 4, 3), bits) == (z != r)
    yes = [(1, 1, 2), (-2, 1, -1)]
    no = [(1, 1, 2), (1, 1, -2)]
    three = [(1, 2, -3), (-1, 3, 2), (-2, 3, 1)]
    for name, p, d, v, clauses, count in [
            ("A", 65521, 3, 2, yes, 1), ("B", 65521, 3, 2, no, 0),
            ("C", 43046749, 3, 3, three, 1),
            ("C+2", 4665673, 3, 5, three, 4),
            ("OR9", 1853020188851977, 9, 4, gate+[(4, 4, 3)], 3),
            ("OR27", 79766443076872509864793, 27, 4, gate+[(4, 4, 3)], 3)]:
        print(f"{name}  p={p}, D={d}, v={v}")
        if p != 65521:
            assert p > (48*v*d**2)**2 and p > 64*(14*v*d+1)**2
        assert factors_for(p, d, v, clauses) == count
    print("All checks passed.")


if __name__ == "__main__":
    main()
