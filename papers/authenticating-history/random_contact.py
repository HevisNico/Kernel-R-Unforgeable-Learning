"""Two first-contact writes. Python 3.10+. Add --cell for the native ODE checks."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from math import exp, log
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
CELL = HERE.parents[1] / "learning-manufacture/dichotomy/read-at-entry/cell.py"
SIGNS = (-1, 1)


def bounds():
    """Outward-rounded rational enclosures from the read-once checks."""
    lib = run_path(str(HERE / "read_bounds.py"))
    B, E, a, h, k, g = (lib[x] for x in ("Box", "exp", "a", "h", "D", "G"))
    assert E(a-B(".5")).hi < (2*a).lo  # h' positive through 1
    assert (B(".9")*E("-4.5")+B("1.2")*h(1)).hi < Q(".9")
    driver = B(".3")*E("1.8")
    assert (driver*h(".65")+B(".9")*E("-9.5")).hi < Q(".9")
    assert (driver*h(".66")).lo > Q(".9")
    assert (1+k/B(".08")).hi < 13
    assert (B("1.1")*(B("2.25")-B("1.65"))).hi < k.lo
    assert (B(".975")/h(".02")).hi < 37
    c = 1+k/B("1.10")
    c.inside("1.83299", "1.83300")
    p, e, rate = B(".010"), B(".60"), a/B(".15")
    x = B("-.010", ".010")
    (c-e-x).inside("1.22", "1.25")

    def w(t):
        return (E(rate*(e+B("1.25")-c+t))-1)/5

    w(x).inside(".01338", ".05671")
    dw = rate*(w(x)+B(".2"))
    dw.inside("1.96", "2.38")
    gain = g*E(2*w(x))
    gain.inside("2.24", "2.45")
    # h' decreases here since a^2 exp(-a t) > exp(-t/2)/4.
    assert (a*a*E(-a*B(".44"))).lo > Q(".25")
    assert (gain*h(".37")).hi < Q(".9") < (gain*h(".44")).lo

    def dh(t):
        return a/(a-B(".5"))*(a*E(-a*t)-E(-t/2)/2)

    assert dh(B(".37")).hi < Q(".65") and dh(B(".44")).lo > Q(".55")
    (2*B(".9")*dw/(gain*B(".55", ".65"))).inside("2.2", "3.5")
    print("Rational enclosures: 0.01338 < write < 0.05671, 2.24 < gain < 2.45")
    print("All skews: 0.37 < latency < 0.44, 2.2 < gap derivative < 3.5")

    def latency_bracket(v, left):
        lo = Q(left)
        hi = lo+Q("0.000000001")
        assert (v*h(lo)).hi < Q(".9") < (v*h(hi)).lo
        return B(lo, hi)

    slow = latency_bracket(g*E(w(-p)+w(B(0))), ".417360028")
    fast = latency_bracket(g*E(w(p)+w(B(0))), ".389634197")
    (slow-fast).inside(".027725829", ".027725833")
    assert Q("2.2")*Q(".001") > 2*Q(".001")+Q(".00000001")
    retained = Q(9, 10)**2-Q(1, 10)**2
    assert retained == Q(4, 5)
    assert Q(8, 10)**2-Q(2, 10)**2 == Q(3, 5)
    print(f"Guard retention: {retained} per view, {retained**4} for four independent pairs")


def record(path):
    y = 0
    heights, sums, orientations, balances = [], [], [], []
    for n, (r, s) in enumerate(path, 1):
        prev = y
        y += (-1)**n*((r-s)//2)
        if not prev and y:
            orientations.append(y)
            balances.append(0)
        if prev or y:
            balances[-1] += (-1)**n*(abs(y)-abs(prev))
        heights.append(abs(y))
        sums.append(r+s)
    return (tuple(heights), tuple(sums)), orientations, balances


def exchangeability():
    """All joint-delay types and all anonymous records through seven returns."""
    alphabet = tuple(product(SIGNS, repeat=2))
    total = checks = 0
    for n in range(1, 8):
        tables = defaultdict(Counter)
        truth, selected = {}, Counter()
        for path in product(alphabet, repeat=n):
            total += 1
            obs, signs, b = record(path)
            counts = tuple(path.count(p) for p in alphabet)
            if obs[0] == (1, 1, 0, 1, 0):
                selected[counts] += 1
            for i in range(len(signs)):
                for j in range(i):
                    key = (obs, i, j)
                    truth[key] = b[i]*b[j] == 0
                    tables[key][counts] += signs[i]*signs[j]
        for key, sums in tables.items():
            assert (not any(sums.values())) == truth[key]
        checks += len(tables)
        if n == 5:
            assert sum(selected.values()) == 8
            assert set(selected.values()) == {2}
            assert all(sorted(v) == [0, 1, 1, 3] for v in selected)
    print(f"Exchangeability: {total} paths, {checks} record/excursion pairs checked")
    assert Q(8, 4**5) == Q(1, 128)
    print("Five-return example: 8/1024, maximum under exchangeability 2/20")


A, C = log(4), 1+log(2.5)/1.1
G = 1.2*exp(.6)


def latency(g):
    lo, hi = 0., 1.
    for _ in range(55):
        t = (lo+hi)/2
        if g*A/(A-.5)*(exp(-t/2)-exp(-A*t)) < .9:
            lo = t
        else:
            hi = t
    return (lo+hi)/2


def write(x):
    return .2*(exp(A/.15*(1.85-C+x))-1)


def gains(first, second):
    return tuple(G*exp(write(i*first)+write(i*second)) for i in (1, -1))


def gap(z):
    fast, slow = gains(.010, z)
    return latency(slow)-latency(fast)


def near(x, y):
    assert abs(x-y) < 3e-8, (x, y)


def mapping():
    print("Signed relative skew    Predicted unordered read gap")
    for n in (-10, -9, -1, 0, 1, 9, 10):
        print(f"{n/1000:+.3f}                  {gap(n/1000):.9f}")
    for signs in product(SIGNS, repeat=4):
        for flips in product(SIGNS, repeat=4):
            observed = tuple(a*b for a, b in zip(signs, flips))
            assert all((gap(r*.003) > gap(0)) == (r == 1) for r in observed)
            assert tuple(a*b for a, b in zip(signs, observed)) == flips
    print("16 angular words x 16 orientations checked")


def prepared(Cell):
    c = Cell([log(g) for g in (.3, 1.2, .3)])
    for i, port in enumerate((2, 2, 2, 1)):
        c.deliver(port, 10.*i)
    c.run_to(50.)
    assert not c.fires
    for n in range(11):
        t = 50.+14*n
        c.deliver(2, t)
        c.deliver(0, t+1)
        c.run_to(t+13)
        assert len(c.fires) == n+1 and not any(c.H) and c.P == 0
        near(c.b, min(1.1, .18+.1*n))
        for v, expected in zip(c.z, (.3, G, .3*exp(1.8))):
            near(exp(v), expected)
    return c


def pair(proto, sign, x, wait, omit=()):
    cells = [deepcopy(proto), deepcopy(proto)]
    origin = 210.
    movie = []
    for n, (t, skew) in enumerate(((origin+1, .01*sign), (origin+11.3, x))):
        for i, c in zip((-1, 1), cells):
            c.deliver(2, t+i*skew/2)
            c.run_to(t+.75)
            assert len(c.fires) == 12+n
            near(c.fires[-1], t+i*skew/2+latency(.3*exp(1.8)))
        times = tuple(c.fires[-1] for c in cells)
        movie.extend(sorted(times))
        if n not in omit:
            for c, other in zip(cells, reversed(times)):
                c.deliver(1, other+.6)
        for c in cells:
            c.run_to(t+4)
            assert c.P == 0 and not any(c.H) and all(v is None for v in c.pulse)
            near(c.y[0], .1)
            near(c.b, 1.1)
    cue = origin+16+wait
    read = []
    for i, c in zip((1, -1), cells):
        dose = sum(write(i*v) for n, v in enumerate((sign*.01, x)) if n not in omit)
        value = G*exp(dose)
        near(exp(c.z[1]), value)
        c.deliver(1, cue)
        c.run_to(cue+.55)
        assert len(c.fires) == 14 and c.minE > 0
        near(c.fires[-1]-cue, latency(value))
        read.append(c.fires[-1]-cue)
    return movie, read[1]-read[0]


def recurrent():
    """Gain-2 recurrent pair from PR 175 with a different delay and preparation."""
    Cell = run_path(str(CELL))["Cell"]
    base = Cell([log(2)]*3)
    for n in range(8):
        t = 13.*n
        base.deliver(2, t)
        base.run_to(t+.60)
        assert len(base.fires) == n+1
        base.deliver(1, base.fires[-1]+.578)
        base.run_to(t+12)
        assert base.P == 0 and not any(base.H)
        near(base.b, .18+.1*n)
        for g in base.z:
            near(g, log(2))

    dose = .2*(exp(A/.15*(.578+1.25-C+.010))-1)
    target = latency(2)-latency(2*exp(2*dose))
    near(dose, .00947513550)
    near(target, .018758553615)
    movies = {}
    for u, v, k in product(SIGNS, repeat=3):
        path = ((-u, u), (k, k), (u, -u), (v, -v), (v, -v))
        obs, orientations, balances = record(path)
        assert obs[0] == (1, 1, 0, 1, 0) and balances[0] == 0
        assert orientations == [u, v]
        cells = [deepcopy(base), deepcopy(base)]
        movie = []
        arrivals = (104., 104.)
        for n in range(6):
            for c, t in zip(cells, arrivals):
                c.deliver(0 if n else 2, t)
                c.run_to(t+.60)
                assert len(c.fires) == 9+n
                near(c.fires[-1]-t, latency(2))
            f, g = (c.fires[-1] for c in cells)
            movie.extend(sorted((f, g)))
            near(abs(g-f), .01*int(n in (1, 2, 4)))
            for i, c, peer in zip(SIGNS, cells, (g, f)):
                c.deliver(1, peer+.578)
                c.run_to(max(f, g)+3)
                assert c.P == 0 and not any(c.H) and c.minE > 0
                near(c.b, min(1.1, .98+.1*n))
                hits = int(n >= 2 and u == -i)+int(n >= 4 and v == -i)
                near(c.z[1], log(2)+hits*dose)
            if n < 5:
                r, s = path[n]
                arrivals = (g+11.3+.005*s, f+11.3+.005*r)
        for value, previous in zip(movie, movies.setdefault(k, movie)):
            near(value, previous)
        cue = max(f, g)+4
        for c in cells:
            c.deliver(1, cue)
            c.run_to(cue+.54)
            assert len(c.fires) == 15
        near(abs(cells[0].fires[-1]-cells[1].fires[-1]), target if u == v else 0)
    print(f"Native recurrent pair: all 8 paths, read gaps 0 or {target:.9f}")


def simulate():
    proto = prepared(run_path(str(CELL))["Cell"])
    count = 0
    for n in (0, 1, 5, 9, 10):
        reference = None
        for sign, polarity in product(SIGNS, repeat=2):
            x = polarity*n/1000
            dates, signed = pair(proto, sign, x, 30 if sign < 0 else 0)
            if reference is None:
                reference = dates
            for before, after in zip(reference, dates):
                near(before, after)
            near(signed, sign*gap(sign*x))
            count += 1
    for omitted in ((0,), (1,), (0, 1)):
        rows = [abs(pair(proto, 1, x, 0, omitted)[1]) for x in (-.005, .005)]
        near(*rows)
        count += 2
    print(f"Native cell.py: public preparation, {count} paired runs including 6 omission controls")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cell", action="store_true", help="run the repository simulator")
    args = parser.parse_args()
    bounds()
    mapping()
    exchangeability()
    if args.cell:
        simulate()
        recurrent()
