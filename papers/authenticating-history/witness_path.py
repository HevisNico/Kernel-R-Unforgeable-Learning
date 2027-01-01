"""Reproduce the finite examples in witness-path.md. Python 3.10+.

Tracking, motion bounds and geometry use fractions. The final mode sweep
uses floating point and is only a numerical cross-check of the algebra.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from math import cos, pi, sin, tan


def dist2(a, b):
    return sum((x-y)**2 for x, y in zip(a, b))


def rotate(point, c, s):
    x, y = point
    return c*x-s*y, s*x+c*y


def match(a, b):
    """Minimum squared cost by exact subset DP. Refuse on ties."""
    if len(a) != len(b) or not a:
        raise ValueError("Two nonempty frames of equal size are required.")
    # Each used-column mask retains (minimum cost, one path, unique).
    states = {0: (0, (), True)}
    for x in a:
        after = {}
        for used, (score, path, unique) in states.items():
            for j, y in enumerate(b):
                key = used | (1 << j)
                if key == used:
                    continue
                cost = score + dist2(x, y)
                if key not in after or cost < after[key][0]:
                    after[key] = cost, path+(j,), unique
                elif cost == after[key][0]:
                    after[key] = cost, path+(j,), False
        states = after
    _, answer, unique = states[(1 << len(b))-1]
    return answer if unique else None


def exhaustive(a, b):
    costs = [(sum(dist2(x, b[j]) for x, j in zip(a, perm)), perm)
             for perm in permutations(range(len(a)))]
    best = min(costs)[0]
    return [perm for cost, perm in costs if cost == best]


def atan_bounds(x):
    # Alternating series, with the first omitted positive term.
    assert 0 < x < 1
    lower = sum((-1)**i * x**(2*i+1)/(2*i+1) for i in range(24))
    return lower, lower + x**49/49


def certified_square():
    # rlo < sqrt(2) < rhi. Use Machin's identity for pi.
    rlo, rhi = Q("1.41421356"), Q("1.41421357")
    assert rlo**2 < 2 < rhi**2
    a, b = atan_bounds(Q(1, 5))
    c, e = atan_bounds(Q(1, 239))
    quarter_lo, quarter_hi = 4*a-e, 4*b-c
    assert Q(".78539816") < quarter_lo < quarter_hi < Q(".78539817")
    error, travel = Q(".002"), Q("1.106")
    # x <= asin(x) <= x/sqrt(1-x^2), x=error/sqrt(2).
    h = Q(".999998")
    assert 0 < h and h*h < 1-error**2/2
    low = rlo*quarter_lo - 2*error/h
    high = rhi*quarter_hi - 2*error
    assert travel < Q("1.106720") < low < high < Q("1.106721")
    # Two equal rotations through phi, then pi/2 - 2 phi.
    f, g = atan_bounds(Q(7, 17))
    assert 0 < 2*f < 2*g < quarter_lo
    assert rhi*2*g < travel and rhi*(2*quarter_hi-4*f) < travel
    c, s = Q(120, 169), Q(119, 169)
    assert c*c+s*s == 1 and s/(1+c) == Q(7, 17)
    assert 4*(1-s) < travel**2  # even the adjacent alternative is close
    print("Four bodies: 1.106720 < sharp travel bound < 1.106721. Travel <= 1.106.")
    return error, travel, c, s


def exchange():
    error, travel, c, s = certified_square()
    start = ((1, 1), (-1, 1), (-1, -1), (1, -1))
    first = tuple(rotate(p, c, s) for p in start)
    second = tuple(rotate(p, c, s) for p in first)
    last = tuple(rotate(p, 0, 1) for p in start)
    assert last == start[1:]+start[:1]
    near = [perm for perm in permutations(range(4))
            if all(dist2(start[i], first[j]) <= travel**2
                   for i, j in enumerate(perm))]
    assert len(near) == 2 and exhaustive(start, first) == [(0, 1, 2, 3)]
    frames = (start, first, second, last)
    orders = ((2, 3, 0, 1), (3, 1, 2, 0), (1, 0, 3, 2), (3, 0, 1, 2))
    directions = ((1, 0), (0, 1), (-1, 0), (0, -1))
    # Every error points to a compass direction. Cycle through directions
    # between frames. Body indices below score the result only.
    runs = comparisons = 0
    for phases in product(range(4), repeat=4):
        observed = []
        for t, (points, order) in enumerate(zip(frames, orders)):
            frame = []
            for i in order:
                x, y = points[i]
                dx, dy = directions[(phases[i]+t) % 4]
                frame.append((x+error*dx, y+error*dy))
                assert dist2(frame[-1], points[i]) == error**2
            observed.append(frame)
        radius = Q(1)
        footprint = Q(".25")
        witness = [j for j, z in enumerate(observed[0])
                   if dist2(z, (1, 1)) < (radius-error-footprint)**2]
        assert len(witness) == 1
        index = witness[0]
        for j in range(3):
            a, b = observed[j:j+2]
            links = match(a, b)
            assert links is not None and exhaustive(a, b) == [links]
            assert tuple(orders[j+1][i] for i in links) == orders[j]
            index = links[index]
            comparisons += 1
        # The reader is now with the occupant of the original site.
        # The site of the local action follows the first body instead.
        target = observed[-1][index]
        assert dist2(target, (-1, 1)) == error**2
        assert last[3] == (1, 1) and orders[-1][index] == 0
        assert error+Q(".02")+Q(".10")+Q(".20") < radius
        runs += 1
    # Continue one example at one frame per unit through the verdict.
    # This verifies the attribution layer, with the R timings from first-origin.
    points = observed[-1]
    for instant in range(4, 172):
        order = tuple((instant+j) % 4 for j in range(4))
        frame = tuple(last[i] for i in order)
        links = match(points, frame)
        assert links is not None
        index = links[index]
        assert order[index] == 0
        points = frame
    # T=163, with coverage through the extra margin of the reciprocal guard.
    assert 163+Q("7.601") < instant == 171
    target = points[index]
    assert target == (-1, 1) and points[order.index(3)] == (1, 1)
    assert error+Q(".02")+Q(".10")+travel*Q(".18") < radius
    assert target != points[order.index(3)]
    print("First gap: 2 displacement-compatible permutations, 1 minimum-cost match.")
    print(f"Exchange: {runs} error patterns, {comparisons} matches checked by enumeration.")
    print("Tracked body: (1,1) to (-1,1). Reader assigned to the occupant of (1,1).")
    print("Extended run: coverage through time 171. Delivery radius bound < 1 through 171.18.")


def first_motion():
    # A local material velocity U plus a quarter turn times omega*a.
    # Square rotation rate phi at (1,1), face spin 6*phi, a=1/4.
    # Units of velocity here are phi/2.
    u = (-2, 2)
    points = ((1, 0), (0, 1), (-1, 0), (0, -1))
    velocities = [(u[0]-3*y, u[1]+3*x) for x, y in points]
    signs = [v[0]*w[0]+v[1]*w[1] for v, w in
             zip(velocities, velocities[1:]+velocities[:1])]
    assert signs == [20, 8, -4, 8]
    print("First velocities: scaled adjacent products 20, 8, -4, 8 (signs +,+,-,+).")


def boundary():
    # Two bodies, radius 1. True centres turn through pi/2 - 2 asin(3/5).
    x, y = Q(4, 5), Q(3, 5)
    assert x*x+y*y == 1 and x > y
    a, b = ((x, 0), (-x, 0)), ((0, x), (0, -x))
    for sign in (-1, 1):
        p, q = (x, sign*y), (y, sign*x)
        assert dist2(p, a[0]) == y*y
        assert dist2(q, b[int(sign < 0)]) == y*y
        assert dist2(p, (-x, -sign*y)) == 4
        assert dist2(q, (-y, -sign*x)) == 4
    assert len(exhaustive(a, b)) == 2 and match(a, b) is None
    print("Threshold example: identical reports, opposite destinations, 2 optima, refused.")


def modes():
    # Check the Hermitian matrix inequality and the squared difference.
    count = 0
    for k in range(2, 81):
        theta = pi/k
        s = sin(theta)
        for j in range(20):
            alpha = theta*j/40
            beta, t = theta-2*alpha, tan(alpha)
            for m in range(1, k):
                q = sin(m*theta)/s
                b, y = q*beta, q*t
                c = (1+t*t)/(1-y*y)
                g = complex(sin(m*theta), -cos(m*theta))
                left = cos(b)-y*(1+c)*sin(b)
                right = abs(1-c*sin(b)*g)
                j0 = ((1-y*y)**2/(1+t*t)+1+t*t-2*y*y)/2
                diff = 2*c*sin(b)*(q*s-y*(1+1/c)*cos(b)-j0*sin(b))
                assert abs(left*left-right*right-diff) < 1e-10
                assert left+1e-10 >= right and j0 <= cos(2*alpha)+1e-10
                count += 1
    print(f"Floating-point cross-check only: {count} nonconstant Fourier modes.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    first_motion()
    exchange()
    boundary()
    modes()
