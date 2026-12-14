"""Finite checks for Quadratic fooling for parity selectors.

Run with Python 3.10+ and the standard library. The polynomials below use
monomial bit masks, symmetric difference for addition and Boolean reduction
for multiplication. All counts and exponent comparisons are exact.
"""

from fractions import Fraction
from itertools import combinations, product


def require(condition):
    if not condition:
        raise ArithmeticError("identity failed")


def mul(f, g):
    ans = set()
    for x in f:
        for y in g:
            ans.symmetric_difference_update({x | y})
    return ans


def family(n):
    for k in range(1 << len(n)):
        yield {j for i,j in enumerate(n) if k >> i & 1}


def check_selector():
    # The centre is bit 0. Affine leaf forms may include a constant
    # because other slots may have been pinned arbitrarily.
    def select(x, y):
        return x ^ mul({1},x ^ y)

    forms = list(family([0,2,4,8]))
    count = 0
    for x,y,u,v in product(forms, repeat=4):
        observed = mul(select(x,y),select(u,v))
        require(observed == select(mul(x,u),mul(y,v)))
        require(all(w.bit_count() <= 3 for w in observed))
        for b,c in ((2,4),(2,8),(4,8)):
            projected = ((b in x and c in u) ^ (c in x and b in u)
                         ^ (b in y and c in v) ^ (c in y and b in v))
            require(((1 | b | c) in observed) == projected)
        count += 1
    print(f"Equal centres: {count} affine quadruples, {3*count} cubic projections.")


def check_mixed():
    # Rows with a free centre against arbitrary affine labels.
    count = isolated = 0
    for left,right in product(family([0,2,4,8]),repeat=2):
        star = left ^ mul({1},left ^ right)
        for label in family([0,1,2,4,8]):
            observed = mul(star,label)
            term = (3 in star and 4 in label) ^ (5 in star and 2 in label)
            require((7 in observed) == term)
            if 3 in star and 4 in label and 2 not in label:
                require(7 in observed)
                isolated += 1
            count += 1
    print(f"Star against label: {count} products, {isolated} isolated coefficients.")


def check_matching():
    # On a selected four-set, edges 01 and 23 have unique owners 0 and 1.
    # Other edges can be absent or have any nonempty subset of three owners.
    # No restriction to stars is necessary for this local implication.
    valid = comparisons = 0
    for a,b,c,d in product(range(8),repeat=4):
        if (a and b) or (c and d):
            continue
        masks = {3:1,12:2,5:a,10:b,9:c,6:d}
        rows = [{edge for edge,owners in masks.items() if owners >> i & 1}
                for i in range(3)]
        projections = [15 in mul(rows[i],rows[j]) for i,j in combinations(range(3),2)]
        for test in range(8):
            value = sum((test >> i & 1)*bit for i,bit in enumerate(projections)) & 1
            require(value == (test & 1))
            comparisons += 1
        valid += 1
    print(f"Unique perfect matching: {valid} ownership patterns, "
          f"{comparisons} quadratic tests.")


def forest_size(edges):
    parents = {}

    def root(a):
        while parents.setdefault(a,a) != a:
            a = parents[a]
        return a

    size = 0
    for a,b in edges:
        x,y = root(a),root(b)
        if x != y:
            size += 1
            parents[x] = y
    return size


def check_forests():
    # On each side leaves have three possible minimal obstructions.
    # 0 = repeated edge, 1 = private but adjacent to opposite centre,
    # 2 = clean. Group permutations within each side. Both lists have
    # a private edge. Additional adjacencies can only increase forest rank.
    profiles = []
    for length in range(4,9):
        for repeated in range(length):
            for crossed in range(length-repeated+1):
                clean = length-repeated-crossed
                profiles.append([0]*repeated+[1]*crossed+[2]*clean)
    count = tight = 0
    for left,right in product(profiles,repeat=2):
        edges = []
        for i,k in enumerate(left):
            if k != 2:
                edges.append((i+2,k))
        for j,k in enumerate(right):
            if k != 2:
                edges.append((j+10,1-k))
        # If either private leaf is clean, failure needs a cross edge.
        for i,k in enumerate(left):
            for j,l in enumerate(right):
                if min(k,l) > 0 and max(k,l) == 2:
                    edges.append((i+2,j+10))
        bound = len(left)+len(right)-1
        rank = forest_size(edges)
        require(rank >= bound)
        tight += rank == bound
        count += 1
    print(f"Two-centre forest bound: {count} incidence profiles, {tight} tight.")


def check_exponents():
    # Check every strict inequality used at the lower endpoint for delta.
    # The exponent in (3) itself is zero there. It becomes negative
    # for delta strictly above that endpoint.
    for a in range(4,101):
        h = 2*a
        delta = Fraction(3,h+2)
        require(0 < delta < Fraction(1,2))
        require(2-(h-1)*delta < 0)
        require(1-a*delta < 0)
        require(2-(2*a+1)*delta < 0)
        require(3-(h+2)*delta == 0)
        for q in (2,3):
            require(4-q-(h+1-q)*delta < 0)
        for q in range(4):
            require(4-q-(2*h-2*q-1)*delta < 0)
        if a in (4,5,9):
            print(f"Parity length {a}: s < {2-delta}.")
    print("All auxiliary exponent inequalities hold for a = 4 through 100.")


if __name__ == "__main__":
    check_selector()
    check_mixed()
    check_matching()
    check_forests()
    check_exponents()
