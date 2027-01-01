"""Finite checks for 'Can a return recognise itself?'.

Run with Python 3.10+ and the standard library. The enumeration is exact.
Only the final analytic bounds and the rounding of printed decimals use floats.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import e, exp, gcd, sqrt


def sites(d):
    return range(1 << d)  # sign strings as subsets of the positive positions


def cycle(d):
    return [tuple((i+s) % d for i in range(d)) for s in range(d)]


def ring(d):
    shifts = cycle(d)
    return shifts + [p[::-1] for p in shifts]


def apply(x, p):
    return sum(((x >> i) & 1) << j for i, j in enumerate(p))


def distance(x, y):
    return (x ^ y).bit_count()


def separate():
    # 16 inputs, 8 opposite pairs, 4 pairs have answer +1. rho = 1/2.
    d = 4
    xs = sites(d)
    readers = []
    for group in combinations(range(8), 4):
        readers.append(tuple(1 if min(x, 15-x) in group else -1 for x in xs))
    assert len(readers) == 70
    numerators = []
    for f in readers:
        assert sum(f) == 0 and f == f[::-1]
        conditional = [sum(3**(d-distance(x,y))*f[x] for x in xs) for y in xs]
        for g in readers:
            numerators.append(sum(v*w for v, w in zip(conditional, g)))
    corr = F(max(numerators), len(xs)*4**d)
    assert corr == F(1, 4)
    print("Balanced even reader pairs:", len(numerators), "best agreement:", (1+corr)/2)


def frames(d, group):
    # Directly mix the observed pair over all frames and both polarities.
    # Given the frame the local likelihood ratios are 3/2 and 1/2.
    xs = sites(d)
    permuted = [[apply(x, p) for p in group] for x in xs]
    orbits = Counter(x.bit_count() for x in xs if min(permuted[x]) == x)
    expected = sum(F(number, 4**k) for k, number in orbits.items() if k and k%2 == 0)
    den = 2*len(group)*(2**d)
    values = [3**h + 3**(d-h) for h in range(d+1)]
    excess = [sum(values[distance(y, z)] for z in images)-den
              for images in permuted for y in xs]
    assert sum(excess) == 0
    assert F(sum(n*n for n in excess), den**2 * len(xs)**2) == expected
    return F(1,2) + F(sum(map(abs, excess)), 4 * den * len(xs)**2)


def groups():
    # Subset orbits also check the effect of deleting order.
    checks = 0
    for d in range(3, 7):
        rotations = frames(d, cycle(d))
        dihedral = frames(d, ring(d))
        shuffled = frames(d, list(permutations(range(d))))
        assert F(1,2) <= shuffled <= dihedral <= rotations <= 1
        checks += 3
        print("Size", d, "optimal accuracy, rotations / ring / shuffle:",
              rotations, dihedral, shuffled)
    print("Orbit and likelihood comparisons:", checks)


def shifts():
    # Compare every possible nonzero shift difference with the cycle identity.
    # Test distinct real factors u=1/2, v=1/3, and u=-1/3, v=2/3.
    tests = 0
    for d in range(2, 9):
        xs = sites(d)
        for s, perm in enumerate(cycle(d)[1:], 1):
            pairs = Counter()
            for x in xs:
                image = apply(x, perm)
                pairs.update((distance(x,y), distance(image,y)) for y in xs)
            k = d//gcd(d,s)
            for u, v in ((F(1,2),F(1,3)),(-F(1,3),F(2,3))):
                w = [(1+u)**(d-h)*(1-u)**h for h in range(d+1)]
                z = [(1+v)**(d-h)*(1-v)**h for h in range(d+1)]
                lhs = sum(n*w[a]*z[b] for (a,b),n in pairs.items()) / (4**d)
                assert lhs == (1+(u*v)**k)**(d//k)
                tests += 1
    print("Two-shift products:", tests)


def multiply(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in a]


def feedback():
    # A small exact instance, not the asymptotic parameter sequence.
    # d=6, both noise means 1/2. Pulse on a perfect match in any frame.
    # All matrices below use aligned coordinates. The gate is frame-invariant.
    d = 6
    xs = sites(d)
    n = len(xs)
    weight = [[3**(d-distance(u,x)) for x in xs] for u in xs]
    w = 4**d
    accept = []
    for x in xs:
        images = {apply(x,p) for p in ring(d)}
        images |= {n-1-y for y in images}
        accept.append([int(y in images) for y in xs])
    assert accept == list(map(list, zip(*accept)))
    # Numerator for a gate opening and choosing a particular branch.
    # The other choice has the same transition by symmetry.
    compatible = multiply(weight, accept)
    live = [[weight[u][x]*compatible[u][x] for x in xs] for u in xs]
    # Check the entire joint law of X and Y in an intact trial.
    # rho=1/4 gives a product probability of agreement 5/8 at each site.
    intact = multiply(weight, weight)
    for x in xs:
        for y in xs:
            h = distance(x,y)
            assert F(intact[x][y], n*w*w) == F(5**(d-h)*3**h, n*8**d)
    rate = F(sum(map(sum,live)), n*w*w)
    swapped = F(sum(map(sum,accept)), n*n)
    assert rate > swapped
    print("Six-site pulse, intact / exchanged:", rate, swapped)
    joint = [[int(i==j) for j in xs] for i in xs]
    free = joint
    den = n
    for k in range(1, 6):
        joint = multiply(joint, live)
        free = multiply(free, weight)
        den *= w*w
        mass = sum(map(sum, joint))
        survival = F(mass, den)
        tv = 0
        for u in xs:
            for x in xs:
                h = distance(u,x)
                m = F(1,2**k)
                # Independent per-site noise across k unrestricted steps.
                assert F(free[u][x], w**k) == ((1+m)/2)**(d-h)*((1-m)/2)**h
                base = free[u][x]*w**k
                assert joint[u][x] <= base
                tv += abs(joint[u][x]*den - base*mass)
        assert F(tv,2*mass*den) <= 1-survival
        # The next exchange acts on two copies conditioned on being alive.
        marginal = [sum(col) for col in zip(*joint)]
        arm = multiply([marginal], weight)[0]
        swap_next = F(sum(arm[x]*arm[y]*accept[x][y] for x in xs for y in xs),
                      (mass*w)**2)
        assert abs(swap_next-swapped) <= 1-survival**2
        print("Round",k,"survival %.7f  next exchange %.7f" % (survival,swap_next))


def bounds():
    d, rho, z = 16384, 0.1, 7
    false = 4*d*exp(-z*z/2)
    miss = exp(-(sqrt(d)*rho-z)**2/2)
    shuffled = 0.5+rho**2/(4*sqrt(1-rho**4))
    assert false < 1.501e-6 and miss < 4.957e-8
    assert 1-(false+miss)/2 > 0.999999 and shuffled < 0.5026
    print("Analytic bounds, floating point (rounded)")
    print("Upper bounds, false pulse %.10g  miss %.10g" % (false, miss))
    print("Accuracy, ring lower %.10f  shuffle upper %.10f" %
          (1-(false+miss)/2, shuffled))
    # Uniform survival and exchange bounds for the recursive experiment.
    eps = exp(-sqrt(d)/8)
    steps = int(exp(sqrt(d)/16))
    assert steps == 2980 and 1-steps*eps > 0.9996
    print("Feedback size %d, steps %d, survival lower %.9f" %
          (d, steps, 1-steps*eps))
    swap = 4*d*eps/(1-2*steps*eps)
    assert swap < 0.0074
    print("Pulse after exchange given prior survival, upper %.9f" % swap)
    moment = e/d+(1-1/d)*exp(1/(2*d))
    endpoint = 0.5+sqrt(moment-1)/4+1.5*steps*eps
    assert endpoint < 0.5035
    print("Four-step endpoint accuracy, upper %.9f" % endpoint)
    xi = exp(-(d**0.75)/8)
    false_break = steps*xi/(1-steps*eps)
    miss_break = 4*d*xi/(1-2*steps*eps)
    assert max(false_break, miss_break) < 1e-73
    print("Adjacent pairs, upper bounds %.7g false break  %.7g miss" %
          (false_break, miss_break))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    separate()
    groups()
    shifts()
    feedback()
    bounds()
