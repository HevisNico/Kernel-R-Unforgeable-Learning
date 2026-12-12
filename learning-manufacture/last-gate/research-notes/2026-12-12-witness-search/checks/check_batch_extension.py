"""Finite checks for the two Kernel R batch-extension drafts.

Run with Python 3.10+ and assertions enabled. Only standard modules are used.
These finite models do not test the asymptotic host probabilities.
"""
from fractions import Fraction as Fr
from itertools import combinations, product
from random import Random


def subsets(items, cap=None):
    items = tuple(items)
    for k in range(min(len(items), len(items) if cap is None else cap) + 1):
        for sub in combinations(items, k):
            yield frozenset(sub)


def exponent_checks():
    s, h, p, w = map(Fr, ("0.73", "0.01", "0.46", "0.47"))
    D, d, R = map(Fr, ("0.49", "0.492", "0.495"))
    beta = s + h
    assert 1-s < p < w < D < d < R
    assert 2*beta-1 < D
    expansion = -Fr("0.99") + Fr("1.99") * R
    support = beta-d-Fr("0.99")*(1-beta)
    extra = 2-d-3*(1-d)
    assert expansion == -Fr("0.00495") < -Fr("0.004")
    assert support == -Fr("0.0094") < 0
    assert extra == -Fr("0.016") < 0
    assert 1 + 3*(D + beta - 2) < 0
    print("Exact exponents for expansion, support, extra closure rows:",
          expansion, support, extra)


def labels(rows, merge, n):
    # The input cells may already be components from earlier queries.
    names = list(range(n))
    for j in merge:
        group = {names[c] for c in rows[j]}
        root = min(group)
        names = [root if k in group else k for k in names]
    return names


def check_coarsening():
    rng = Random(20261212)
    total = double = charged = 0
    for _ in range(24):
        n = 20
        rows = [tuple(rng.sample(range(n), 5)) for _ in range(9)]
        pool = frozenset(range(5))
        for M in subsets(pool):
            touched = {c for i in M for c in rows[i]}
            if not M or len(touched) < 5*len(M):
                continue
            fine = labels(rows, M, n)
            active = {fine[c] for c in touched}
            for T in subsets(set(range(len(rows)))-M, 4):
                if not T:
                    continue
                remaining = pool-T
                coarse = labels(rows, remaining, n)
                marked = {c for j in remaining for c in rows[j]}
                seen_f, seen_c = set(), set()
                visits, defects, coarse_defects = set(), set(), set()
                order = sorted(T)
                rng.shuffle(order)
                for index,j in enumerate(order):
                    for position,c in enumerate(rows[j]):
                        slot = index, position
                        if fine[c] in seen_f:
                            defects.add(slot)
                        elif fine[c] in active:
                            assert c in marked
                            visits.add(slot)
                        if coarse[c] in seen_c:
                            coarse_defects.add(slot)
                        seen_f.add(fine[c])
                        seen_c.add(coarse[c])
                assert len(visits) == len(active & seen_f)
                assert visits.isdisjoint(defects)
                assert defects <= coarse_defects
                double += bool(visits & coarse_defects)
                # Five-slot model. A closure addition gaining <=3 per row
                # forces at least two defects per added row.
                for cut in range(len(order)):
                    added = len(order)-cut
                    prior = {fine[c] for i in order[:cut] for c in rows[i]}
                    new = len(seen_f-prior)
                    if new <= 3*added and visits:
                        charged += 1
                        forced = {s for s in defects if s[0] >= cut}
                        assert len(forced) >= 2*added
                        assert forced <= coarse_defects-visits
                total += 1
    assert double and charged
    print(total, "coarsenings,", double, "with first visits also coarse defects,",
          charged, "nonempty joint charges")


def invert(matrix):
    # Binary matrix represented by one integer per row.
    n = len(matrix)
    aug = [v | (1 << (n+i)) for i,v in enumerate(matrix)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if (aug[i] >> j) & 1)
        aug[j],aug[pivot] = aug[pivot],aug[j]
        for i in range(n):
            if i != j and (aug[i] >> j) & 1:
                aug[i] ^= aug[j]
    assert all(v % (1 << n) == (1 << i) for i,v in enumerate(aug))
    return [v >> n for v in aug]


def matvec(mat, x):
    return sum(((row & x).bit_count() & 1) << i for i,row in enumerate(mat))


def check_inverse():
    # Five slots, alphabet C3 and threshold 3 in place of nine, A5 and 6.
    # Rows 0 and 1 belong to the same closure. Their union has eight cells.
    rows = ((0,1,2,3,4), (3,4,5,6,7), (7,8,9,10,11))
    private = ((0,1), (5,6), (8,9))
    prescribed = (4,6,11)
    all_sets = list(subsets(range(3)))
    cells = {S: {c for j in S for c in rows[j]} for S in all_sets}
    assert all(len(cells[S]) > 3*len(S) for S in all_sets if S)

    def closure(B):
        scores = {S: 3*len(S)-len(cells[S]-cells[B]) for S in all_sets}
        winner = frozenset.union(*(S for S in all_sets
                                   if scores[S] == max(scores.values())))
        assert scores[winner] == max(scores.values())
        return winner

    assert closure(frozenset({0})) == frozenset({0,1})
    supports = [S for S in all_sets if len(S) <= 2]
    descriptors = [(S, tags) for S in supports
                   for tags in product((1,2), repeat=len(S))]
    closures = [closure(S) for S,_ in descriptors]
    n = len(descriptors)
    cache = {}
    inverses = set()
    off = 0
    for y in product(range(3), repeat=len(prescribed)):
        def evaluate(omega):
            z = list(omega)
            for cell, letter in zip(prescribed,y):
                z[cell] = (z[cell] + letter) % 3
            products = [sum(z[c] for c in row) % 3 for row in rows]
            value = 0
            for j,(S,tags) in enumerate(descriptors):
                if all(products[r] == v for r,v in zip(sorted(S),tags)):
                    value |= 1 << j
            return value

        matrix = []
        for S, tags in descriptors:
            directions = []
            for j,tag in zip(sorted(S),tags):
                a,b = private[j]
                directions.extend(((a,1),(b,tag)))
            v = 0
            for corner in product(range(2),repeat=len(directions)):
                omega = [0]*12
                for bit,(index,step) in zip(corner,directions):
                    omega[index] = bit * step
                v ^= evaluate(omega)
            matrix.append(v)
        inverse = invert(matrix)
        inverses.add(tuple(inverse))
        for i in range(n):
            assert matvec(inverse, matvec(matrix, 1 << i)) == 1 << i
            for j in range(n):
                bit = (inverse[i] >> j) & 1
                if bit:
                    assert closures[i] <= closures[j]
                    off += closures[i] < closures[j]
                # Coefficient i multiplies test j only through the
                # prescribed coordinates in the largest closure K_j.
                local = tuple(yi for yi,c in zip(y,prescribed)
                              if c in cells[closures[j]])
                key = (i,j,local)
                assert cache.setdefault(key,bit) == bit
    assert len(inverses) > 1 and off > 0
    print(len(inverses), "distinct binary inverses of size", n,
          "and", off, "nonzero entries between different closures")


def check_scale_sizes():
    checks = 0
    for p0 in (1, 2, 5, 23, 71, 1031, 10789):
        for b in range(1, 2049):
            t = 1 << (b-1).bit_length()
            length = max(1, (p0+t-1)//t)
            assert b <= t < 2*b
            assert p0//length <= t
            assert 5*t - p0//length >= b
            assert 6*(10*t+1) <= 6*(20*b+1)
            checks += 1
    print(checks, "dyadic scale and frozen group checks")


def check_majority_balls():
    # Up to t fully fixed groups on each side at scale t. Confirm
    # both the majority sign and full polynomial rank of each inner ball.
    count = 0
    for t,b in ((1,1),(2,1),(2,2)):
        total = 10*t+1
        for fixed in range(t+1):
            free = total-fixed
            mon = [sum(1 << i for i in S)
                   for S in subsets(range(free),b)]
            for ones in range(fixed+1):
                for desired in (0,1):
                    center = ((1 << free)-1)*desired
                    points = [center ^ m for m in mon]
                    assert all((ones+x.bit_count() > 5*t) == bool(desired)
                               for x in points)
                    mat = [sum(1 << i for i,m in enumerate(mon) if x & m == m)
                           for x in points]
                    inv = invert(mat)
                    ones_vector = (1 << len(mat))-1
                    assert matvec(inv,matvec(mat,ones_vector)) == ones_vector
                    count += 1
    print(count, "majority balls after partial fixing, all full rank")


def check_parity_change():
    count = 0
    for length in range(1,8):
        for assignments in product((0,1,None), repeat=length):
            free = [i for i,x in enumerate(assignments) if x is None]
            if not free:
                continue
            images = set()
            for bits in product(range(2),repeat=len(free)):
                x = list(assignments)
                for i,bit in zip(free,bits):
                    x[i] = bit
                image = (sum(x) % 2,)+bits[1:]
                images.add(image)
            assert len(images) == 1 << len(free)
            count += 1
    print(count, "invertible changes to a group parity under partial fixing")


def check_anchor():
    # Boolean toy case. Re-anchoring a polynomial at a point exactly
    # deletes all monomials meeting the set fixed to their anchor values.
    rng = Random(527)
    m = 7
    domain = range(1 << m)

    def mobius(a):
        a = list(a)
        for i in range(m):
            for x in domain:
                if x & (1 << i):
                    a[x] ^= a[x ^ (1 << i)]
        return a

    count = 0
    for _ in range(48):
        values = [rng.randrange(2) for _ in domain]
        x = rng.choice(domain)
        anchored = mobius([values[x ^ y] for y in domain])
        for fixed in domain:
            coeff = [c if y & fixed == 0 else 0 for y,c in enumerate(anchored)]
            assert mobius(coeff) == [values[x ^ (y & ~fixed)] for y in domain]
            count += 1
    print(count, "anchored cylinder restrictions")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    exponent_checks()
    check_coarsening()
    check_inverse()
    check_scale_sizes()
    check_majority_balls()
    check_parity_change()
    check_anchor()
