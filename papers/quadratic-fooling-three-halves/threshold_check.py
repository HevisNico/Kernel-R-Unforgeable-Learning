"""Finite checks for Quadratic fooling up to the three-halves exponent.

Python 3.10+ and the standard library only. Binary polynomials are sets of
monomial masks. A set of variables is encoded by the bits of a nonnegative
integer. Sums use symmetric difference and products use Boolean reduction.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, perm


def require(condition):
    if not condition:
        raise ArithmeticError("finite check failed")


def multiply(left, right):
    terms = set()
    for a in left:
        for b in right:
            terms.symmetric_difference_update({a | b})
    return terms


def restrict(terms, x, value):
    out = set()
    for a in terms:
        if value or not (x & a):
            out.symmetric_difference_update({a & ~x})
    return out


def subsets(n):
    return [i for i in range(1 << n) if i.bit_count() >= 2]


def nonlinear_slots(terms):
    out = 0
    for a in terms:
        if a.bit_count() >= 2:
            out |= a
    return out


def walsh_weight(terms, n):
    table = [(-1)**sum(x & a == a for a in terms) for x in range(1 << n)]
    for bit in range(n):
        mask = 1 << bit
        for i in range(1 << n):
            if not (i & mask):
                a, b = table[i], table[i | mask]
                table[i], table[i | mask] = a+b, a-b
    require(sum(v*v for v in table) == 1 << (2*n))
    return min(i.bit_count() for i, v in enumerate(table) if v)


def check_examples():
    for a in (3,4):
        terms = {1 << i for i in range(1, a+1)}
        terms |= {1 | (1 << i) for i in range(1, 2*a+1)}
        k, tau = nonlinear_slots(terms).bit_count(), walsh_weight(terms, 2*a+1)
        require((k,tau) == (2*a+1,a))
        print(f"Selector of two {a}-bit parities: k={k}, tau={tau}.")
        for p,q in product((0,1), repeat=2):
            terms = {3} | {1 << i for i in range(2,a+2)}
            if p:
                terms.add(1)
            if q:
                terms.add(2)
            require(nonlinear_slots(terms) == 3 and walsh_weight(terms,a+2) == a)
    print("All 8 shifted single-product examples have k=2 and tau=a.")


def check_selector_overlap():
    # Conditional sums for the selector on two triples. Enumerate all
    # identifications of exactly three slots between two independent rows.
    def sign(x):
        selected = 0b1110000 if x & 1 else 0b1110
        return (-1)**((x & selected).bit_count())

    def sums(order):
        table = [0]*8
        for x in range(128):
            y = sum(((x >> i) & 1) << j for j,i in enumerate(order))
            table[y] += sign(x)
        return table
    left = [sums(order) for order in combinations(range(7),3)]
    right = [sums(order) for order in permutations(range(7),3)]
    gaps = Counter(Fraction(abs(sum(i*j for i,j in zip(f,g))),2*8*16**2)
                   for f in left for g in right)
    require(gaps == {Fraction(1,8): 24, Fraction(0): 7326})
    require(Fraction(gaps[Fraction(1,8)],2) == 12)
    print(f"Three-slot selector overlaps: {sum(gaps.values())} identifications, "
          "24 with linear gap 1/8, all others zero.")


def check_restrictions():
    # The affine part does not affect nonlinearity of either restriction.
    size = stars = 0
    for n in (3,4):
        possible = subsets(n)
        for mask in range(1 << len(possible)):
            terms = {a for j,a in enumerate(possible) if mask >> j & 1}
            if nonlinear_slots(terms).bit_count() < 3:
                continue
            for i in range(n):
                y = 1 << i
                affine = all(not nonlinear_slots(restrict(terms,y,c)) for c in (0,1))
                star = all(a.bit_count() == 2 and a & y for a in terms)
                require(affine == star)
                stars += affine
                size += 1
    print(f"Restriction dichotomy: {size} nonlinear-part and slot choices, "
          f"{stars} stars at the chosen slot.")


def check_mixed():
    # Two private variables, two remote variables and one shared bit.
    def difference(f):
        return tuple(((f >> i) ^ f) & 1 for i in range(4))

    delta = [difference(f) for f in range(16)]
    def linear(v):
        return v[0] == 0 and v[3] == v[1] ^ v[2]

    def tensor(f,g):
        return tuple(tuple(i*j for j in delta[g]) for i in delta[f])

    def bilinear(T):
        return all(linear(row) for row in T) and all(linear(col) for col in zip(*T))

    accepted = tested = 0
    for f0,f1 in product(range(1,15), repeat=2):
        for g0,g1 in product(range(16), repeat=2):
            tested += 1
            left, right = tensor(f0,g0), tensor(f1,g1)
            premise = left == right and bilinear(left)
            zero = g0 in (0,15) and g1 in (0,15)
            rigid = (delta[f0] == delta[f1] and delta[g0] == delta[g1]
                     and linear(delta[f0]) and linear(delta[g0]))
            require(premise == (zero or rigid))
            accepted += premise
    print(f"Mixed differences: {tested} cases, {accepted} cases with a fixed bilinear form "
          "including the zero form, no exceptions.")


def check_exterior():
    # Project products onto coefficients with >=2 slots on each side.
    # Bit 0 is the old slot y. Bits 1,2,3 are fresh. 4,5 are extra fresh
    # positions of a possible second row. Bits 6,7,8 are old free bits.
    X, Z = 0b111000000, 0b111110
    y = 1
    old = [i << 6 for i in subsets(3)]
    def window(terms):
        return frozenset(a for a in terms if (a & X).bit_count() >= 2
                         and (a & Z).bit_count() >= 2)

    # All homogeneous and inhomogeneous nonlinear parts on four slots.
    choices = subsets(4)
    comparisons = 0
    star_tests = 0
    for i in range(1 << len(choices)):
        terms = {a for j,a in enumerate(choices) if i >> j & 1}
        if nonlinear_slots(terms).bit_count() < 3:
            continue
        for bit in (0,1):
            row = restrict(terms,y,bit)
            if not nonlinear_slots(row):
                continue
            images = []
            for a in old:
                v = window(multiply(row,{a}))
                require(v and all(w & X == a for w in v))
                images.append(v)
                comparisons += 1
            require(len(set.union(*(set(v) for v in images))) == sum(map(len,images)))
            for x in (64,128,256):
                for z in (2,4,8):
                    crossing = {x | z}
                    require(not window(multiply(row,crossing)))
                    require(not window(multiply(set(old),crossing)))
        if all(not nonlinear_slots(restrict(terms,y,b)) for b in (0,1)):
            for contaminated in (2,4,8):
                free = [z for z in (2,4,8) if z != contaminated and y | z in terms]
                require(free)
                z = free[0]
                for a in old:
                    test = multiply(terms,{a})
                    require((a | y | z) in test)
                    star_tests += 1

    # A second row with two fresh hits and another active nonlinear slot
    # contributes a coefficient unavailable to the first row.
    two_hit = 0
    for pair in combinations((2,4,8),2):
        names = (*pair,16,32)
        new_masks = [sum(v for j,v in enumerate(names) if a >> j & 1)
                     for a in choices]
        for i in range(1 << len(choices)):
            other = {a for j,a in enumerate(new_masks) if i >> j & 1}
            if nonlinear_slots(other).bit_count() < 3:
                continue
            for a in old:
                require(any(t & (16|32) for t in window(multiply(other,{a}))))
                two_hit += 1

    # One fresh neighbour is insufficient for the star argument. The two
    # exterior products y*z and w*z have cancelling four-slot coefficients
    # when multiplied by w*x and y*x, but either interior leakage is cubic.
    z, w, x = 2, 4, 8
    require(not (multiply({y|z},{w|x}) ^ multiply({w|z},{y|x})))
    require((y|w|x) in multiply({y},{w|x}))
    print(f"Exterior projections: {comparisons} nonlinear, {two_hit} "
          f"two-hit, {star_tests} star, one single-product cancellation.")


def check_component():
    # For two rows meeting in exactly two slots, enumerate every nonlinear
    # part active on three or four slots and the loss of their residual.
    pool = []
    terms = subsets(4)
    for i in range(1 << len(terms)):
        polynomial = {a for j,a in enumerate(terms) if i >> j & 1}
        if nonlinear_slots(polynomial).bit_count() >= 3:
            pool.append(polynomial)
    # Represent a polynomial by a bit set of masks, precompute the active
    # slots on monomials other than the unique possible common edge.
    def summary(poly, shift):
        names = nonlinear_slots(poly-{3})
        return (names & 3) | ((names & 12) << shift), 3 in poly
    left = Counter(summary(p,0) for p in pool)
    right = Counter(summary(p,2) for p in pool)
    total = min_slots = 0
    for (a,e),x in left.items():
        for (b,f),y in right.items():
            support = (a | b | (3 if e != f else 0)).bit_count()
            require(support >= 3)
            min_slots = min(support,min_slots or support)
            total += x*y
    print(f"Nonlinear sums in two overlapping rows: {total} pairs, "
          f"minimum residual support {min_slots}.")


def check_orientation():
    # Keep both product slots as variables. A nonzero residual form uses
    # both endpoints exactly when the orientations and coefficients differ.
    cases = 0
    for p,q,i,j in product((0,1), repeat=4):
        def row(reverse):
            u,v = (2,1) if reverse else (1,2)
            return {3} | ({u} if p else set()) | ({v} if q else set())
        require(row(i) ^ row(j) == ({1,2} if p != q and i != j else set()))
        cases += 1
    # Count avoidance of marked vertices by a sample without replacement
    # and two independent labels per repeated product in the coupled model.
    events = 0
    for n in range(4,8):
        pairs = list(combinations(range(n),2))
        for a,t,j in product(range(4),range(1,4),(1,2)):
            labels = list(combinations(range(n),a))
            def avoids(xs):
                return all(v >= j for v in xs)
            safe = sum(map(avoids,labels))
            for b in range(t+1):
                good = sum(all(avoids(edge) for edge in group)
                           for group in combinations(pairs,b))
                prob = Fraction(good,comb(len(pairs),b))*Fraction(safe,len(labels))**(2*t)
                formula = (Fraction(comb(comb(n-j,2),b),comb(comb(n,2),b))
                           * Fraction(comb(n-j,a),comb(n,a))**(2*t))
                require(prob == formula)
                events += 1
    print(f"Ordered product slots: {cases} orientations and coefficient choices, "
          f"{events} exact avoidance probabilities.")


def check_sampling():
    # Restricted growth sequences encode equality patterns canonically.
    cases = 0
    for N,a,t in [(4,3,2), (5,3,2), (5,3,3), (6,3,2), (6,4,2)]:
        counts = Counter()
        for rows in product(permutations(range(N), a), repeat=t):
            names = {}
            pattern = tuple(names.setdefault(x,len(names)) for row in rows for x in row)
            counts[pattern] += 1
        total = perm(N,a)**t
        require(sum(counts.values()) == total)
        for pattern,count in counts.items():
            b = len(set(pattern))
            require(Fraction(count,total) == Fraction(perm(N,b),total))
            cases += 1
    print(f"Exact injective equality-pattern probabilities: {cases} cases.")


if __name__ == "__main__":
    check_examples()
    check_selector_overlap()
    check_restrictions()
    check_mixed()
    check_exterior()
    check_component()
    check_orientation()
    check_sampling()
