"""Checks for shared-trace.md. Python 3.10+ and local interval bounds.

Exact integer predicates on polygonal data. Two illustrative data generators
use floating point, separately from the analytic estimates in the note.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, cos, hypot, pi, sin
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace

s = SimpleNamespace(**run_path(str(Path(__file__).with_name("same_disk.py"))))
N = 128
# Radius 5 faces at (-20,0) and (20,0). The return to vertex 0 is implicit.
STENCIL = [(-10, -9), (-10, 10), (-30, 10), (-30, -9),
           (30, -7), (30, 11), (10, 11), (10, -7),
           (-32, -13), (-32, 13), (-8, 13), (-8, -11),
           (8, -13), (8, 14), (32, 14), (32, -12)]


def bounds():
    s.cell_bounds()
    assert (s.L*s.h(1)).hi < Q(".168")
    assert s.U.hi < 4*Q(".997")
    assert 8*(Q(".1")-Q(".025")) == Q(".6")
    assert (Q("1.5")*Q("1.003")*s.b.lm).hi < 17
    # pi < 22/7 and sin(x) <= x
    assert Q(22, 7)**2 < 10
    extra = Q(".1")**2*17*(Q("1.10")-Q(".08"))/4
    assert extra == Q(".04335")
    assert Q(10, 64)+extra == Q(".1996") < Q(".2")
    assert (1-Q(".1"))**2 > 4*Q(".2")
    assert Q(".5")-Q(".2") == Q(".3")
    assert Q(".3")**2 < Q(".1")
    assert 7*Q(".4")/Q(".3") < Q("3.14")**2
    print("Ring: energy < 0.19960, squared clearance > 0.10, vertex error <= 0.30.")
    print("Seven edges have total angular variation < pi. Six sites can be renewed.")


def edges(points):
    yield from zip(points, points[1:]+points[:1])


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]


def cross(a, b):
    return a[0]*b[1]-a[1]*b[0]


def distance2(p, a, b):
    ab, ap, bp = sub(b, a), sub(p, a), sub(p, b)
    if dot(ab, ap) <= 0:
        return dot(ap, ap)
    if dot(ab, bp) >= 0:
        return dot(bp, bp)
    return Q(cross(ab, ap)**2, dot(ab, ab))


def ray_word(poly, origin, partner=None):
    """Signed crossings going left across upward cuts are positive.

    Complex similarity times a positive scale sends the two centres to
    (0,0) and (D,0). Shear horizontally to avoid vertices on the cuts.
    """
    direction = (1, 0) if partner is None else sub(partner, origin)
    d = dot(direction, direction)
    assert d > 0
    cuts = [(0, "a")] if partner is None else [(0, "a"), (d, "b")]
    pts = [(dot(direction, sub(p, origin)), cross(direction, sub(p, origin)))
           for p in poly]
    bad = set()
    for x, y in pts:
        for c, _ in cuts:
            if y == 0:
                assert x != c
            elif (c-x) % y == 0:
                bad.add((c-x)//y)
    slope = next(t for t in range(len(bad)+1) if t not in bad)
    pts = [(x+slope*y, y) for x, y in pts]
    word = []
    for (x, y), (u, v) in edges(pts):
        for c, label in (cuts if x < u else reversed(cuts)):
            if (x-c)*(u-c) < 0:
                # Sign of the ordinate of the intersection.
                test = (y*(u-c)+v*(c-x))*(u-x)
                assert test != 0
                if test > 0:
                    word.append(label if u < x else label.upper())
    return "".join(word)


def area(word):
    x = y = total = 0
    for letter in word:
        step = 1 if letter.islower() else -1
        if letter.lower() == "a":
            x += step
        else:
            assert letter.lower() == "b"
            total += step*x
            y += step
    assert x == y == 0
    return total


def stencil_checks():
    a, b = (-20, 0), (20, 0)
    assert ray_word(STENCIL, a, b) == "abAB"
    assert min(distance2(c, p, q) for c in (a, b) for p, q in edges(STENCIL)) >= 49
    crossings = set()
    segments = list(edges(STENCIL))
    for i, j in combinations(range(len(segments)), 2):
        if j-i in (1, len(segments)-1):
            continue
        p, q = segments[i]
        u, v = segments[j]
        r, w = sub(q, p), sub(v, u)
        assert distance2(p, u, v) and distance2(q, u, v)
        assert distance2(u, p, q) and distance2(v, p, q)
        det = cross(r, w)
        if det:
            h, k = Q(cross(sub(u, p), w), det), Q(cross(sub(u, p), r), det)
            if 0 < h < 1 and 0 < k < 1:
                z = p[0]+h*r[0], p[1]+h*r[1]
                assert z not in crossings
                crossings.add(z)
    assert len(crossings) == 9
    print("Stencil: abAB, winding (0,0), area 1, clearance >= 7, 9 double crossings.")


def word_checks():
    count = 0
    for n in (0, 2, 4, 6, 8):
        for letters in product("abAB", repeat=n):
            w = "".join(letters)
            if w.count("a") != w.count("A") or w.count("b") != w.count("B"):
                continue
            v = area(w)
            assert area(w[::-1].swapcase()) == -v
            for i in range(n+1):
                assert area(w[i:]+w[:i]) == v
                for c in "abAB":
                    assert area(w[:i]+c+c.swapcase()+w[i:]) == v
            count += 1
    print(f"Balanced words through length 8: {count} checked under the three moves.")


def renew(poly):
    # Replace each site once by the minimizer at its current neighbours.
    for i in range(N):
        a, b = poly[i-1], poly[(i+1) % N]
        w = a+b
        lo, hi = 0., 2.
        for _ in range(55):
            r = (lo+hi)/2
            if r+r**3 < abs(w):
                lo = r
            else:
                hi = r
        def local(z):
            return (abs(z-a)**2+abs(z-b)**2)/2+(1-abs(z)**2)**2/4
        new = (lo+hi)/2*w/abs(w) if w else 0j
        assert local(new) <= local(poly[i])+1e-12
        poly[i] = new


def ring_examples():
    for m in (-1, 0, 1):
        poly = [complex(cos(2*pi*m*i/N), sin(2*pi*m*i/N)) for i in range(N)]
        renew(poly)
        samples = [(round(z.real*1000)+290*(-1)**i, round(z.imag*1000))
                   for i, z in enumerate(poly)]
        assert all(abs(complex(*p)/1000-z) <= .30 for p, z in zip(samples, poly))
        w = ray_word(samples, (0, 0))
        assert w.count("a")-w.count("A") == m
    print("Numerical renewal: 128 sites replaced per ring, degrees -1, 0, 1 retained.")

def score(loops, objects, faces):
    return [[sum(abs(area(ray_word(loop, o, f))) for loop in loops)
             for f in faces] for o in objects]


def turn_witnesses(z):
    # At full time the inner disk has made a half turn. The two
    # objects outside the support remain fixed. Smooth cubic profile.
    x, y = z[0]-20, z[1]
    u = min(1., max(0., (hypot(x, y)-25)/10))
    angle = pi*(1-3*u*u+2*u**3)
    return 20+x*cos(angle)-y*sin(angle), x*sin(angle)+y*cos(angle)


def pair_checks(moved, objects, faces):
    # After exchange, report candidate bodies by position only.
    # The nonzero score must come from the trace carrying the signs.
    support = [[[abs(area(ray_word(loop, o, f))) for loop in moved]
                for f in faces] for o in objects]
    assert support == [[[0, 0], [1, 0]], [[0, 1], [0, 0]]]
    words = list(product((-1, 1), repeat=4))
    total = hits = ambiguous = 0
    for a, b in product(words, repeat=2):
        obj = (a, b)
        witness = [tuple(-x for x in word) for word in (b, a)]
        for i, j, vote in product(range(2), range(2), words):
            total += 1
            fields = (obj[i] == vote and witness[j] == tuple(-x for x in vote))
            marks = support[i][j]
            paired = sum(marks) == 1 and obj[marks.index(1)] == vote
            assert (fields and paired) == (i+j == 1 and obj[i] == vote)
            hits += fields and paired
            ambiguous += fields and not paired
    assert (total, hits, ambiguous) == (16384, 512, 32)
    print(f"Abstract sign tests: {total} cases, {hits} true matches, {ambiguous} false matches excluded by the trace.")


def exchange():
    # Order objects and faces by their current positions, lower first.
    objects = [(-20, -20), (-20, 20)]
    faces = [(20, -20), (20, 20)]
    loops = [[(x, y+offset) for x, y in STENCIL] for offset in (-20, 20)]
    assert score(loops, objects, faces) == [[1, 0], [0, 1]]
    # ||DT|| <= 1+35*(3/20)*pi < 18. Original spacing <= 1/5,
    # hence moved arc lengths <= 3.6. Rounded errors below 0.01 suffice.
    assert 1+35*Q(3, 20)*Q(22, 7) < 18
    assert Q("3.6")/2+2*Q(".01") < 5
    scale = 1000
    def grid(z):
        return tuple(round(w*scale) for w in z)
    moved = []
    for loop in loops:
        points = []
        for p, q in edges(loop):
            dx, dy = sub(q, p)
            count = 5*(abs(dx)+abs(dy))
            for j in range(count):
                points.append(grid(turn_witnesses((p[0]+j*dx/count, p[1]+j*dy/count))))
        moved.append(points)
    assert [grid(turn_witnesses(w)) for w in faces] == list(map(grid, reversed(faces)))
    assert score(moved, list(map(grid, objects)), list(map(grid, faces))) == [[0, 1], [1, 0]]
    pair_checks(moved, list(map(grid, objects)), list(map(grid, faces)))
    print("Two equal words. Pair scores by position change from [[1,0],[0,1]] to [[0,1],[1,0]].")
    print("Twist data generated numerically. Integer crossing predicates on rounded points.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    bounds()
    ring_examples()
    stencil_checks()
    word_checks()
    exchange()
