"""An R-driven first motion. Python 3.10+, with optional native ODE checks."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product
from math import exp, expm1, log, sqrt
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
FA = run_path(str(HERE / "fixed_action.py"))
CC, RC = FA["CC"], FA["RC"]
SIGNS = (-1, 1)
COLUMNS = ((5, 3), (1, -4), (4, 1))  # quarter units, in the two square axes
TANGENTS = ((-5, 5), (-5, -5), (5, -5), (5, 5))  # half units


def translation(signs):
    return tuple(sum(s*c for s, c in zip(signs, col))/Q(4) for col in zip(*COLUMNS))


def sites(u, spin=5):
    return [(u[0]+x*Q(spin, 10), u[1]+y*Q(spin, 10)) for x, y in TANGENTS]


def dot(v, w):
    return sum(a*b for a, b in zip(v, w))


def adjacent(vectors):
    return list(zip(vectors, vectors[1:]+vectors[:1]))


def readings(vectors):
    dots = [dot(v, w) for v, w in adjacent(vectors)]
    assert all(x != 0 for x in dots)
    return tuple(1 if x > 0 else -1 for x in dots)


def label(signs):
    return "".join("+" if x == 1 else "-" for x in signs)


def exact_margin(v, w):
    """Minimum squared common site error for a tie, plus an attaining pair."""
    v2, w2 = dot(v, v), dot(w, w)
    cross = v[0]*w[1]-v[1]*w[0]
    c = abs(cross)
    square = dot(v, w)**2/(v2+w2+2*c)
    t = (1 if cross >= 0 else -1)*(w2+c)/(v2+c)
    target = (t*(-v[1]), t*v[0])
    residual = tuple((b-a)/(1+abs(t)) for a, b in zip(target, w))
    step = (residual[1], -residual[0]) if t > 0 else (-residual[1], residual[0])
    vp = tuple(a+b for a, b in zip(v, step))
    wp = tuple(a-b for a, b in zip(w, residual))
    assert dot(vp, wp) == 0
    assert dot(residual, residual) == dot(step, step) == square
    return square


def geometry():
    words, radii, alternate, radii3 = set(), [], set(), []
    changes = 0
    print("Timing         Translation    Disk     Rim-weighted")
    for signs in product(SIGNS, repeat=3):
        vec = translation(signs)
        points = sites(vec)
        assert dot(vec, vec) <= 8
        word = readings(points)
        words.add(word)
        other = sites(vec, 3)
        word3 = readings(other)
        alternate.add(word3)
        changes += int(word != word3)
        assert (word3 != word) == (dot(vec, vec) == 8)
        radii3.extend(exact_margin(v, w) for v, w in adjacent(other))
        print(f"{label(signs)}          ({str(vec[0]):>4}, {str(vec[1]):>4})     {label(word)}     {label(word3)}")
        for (v, w), x in zip(adjacent(points), (*vec, -vec[0], -vec[1])):
            assert dot(v, w) == dot(vec, vec)-5*x
            radii.append(exact_margin(v, w))
    assert len(words) == 8 and min(radii) == Q(81, 872)
    assert Q(".30477")**2 < min(radii) < Q(".30479")**2
    assert {sum(t < 0 for t in s) for s in words} == {1, 2}
    print("8 distinct words, 32 exact tie constructions, minimum squared radius 81/872")
    assert changes == 2 and len(alternate) == 7 and min(radii3) == Q(1, 13)
    assert Q(".277")**2 < min(radii3)
    print("Same drive, different inertia: 2 changes in 8, minimum squared radius 1/13")
    return words | alternate


def bounds():
    lib = run_path(str(HERE / "read_bounds.py"))
    B, E, a, root, h = (lib[n] for n in ("Box", "exp", "a", "root", "h"))
    f = root(lambda t: h(t)-B(".5"), ".66657325088078", ".66657325088079")
    assert (B("11.3")+f+1).hi < 13
    # Positive and negative branches for the full aperture, including edges.
    u, eps, error = B("-.002", ".002"), B(".005"), B("-.001", ".001")
    (u+eps-error).inside(0, 1)
    (u-eps-error).inside(-1, 0)
    (1+u-eps-error).inside(0, 1)
    (1+u+eps-error).inside(1, 2)
    attenuation = E(-a*(1-2*eps))
    attenuation.inside(".253", ".254")
    relative = E(a*error)
    relative.inside(".99861", "1.00139")
    # sqrt(34)/4 + 2 sqrt(17)/4 < 3.521
    assert 34 < Q("5.831")**2 and 17 < Q("4.124")**2
    assert (Q("5.831")+2*Q("4.124"))/4 < Q("3.521")
    assert Q("3.521")*Q(".00139") < Q(".005")
    assert Q("2.829")**2 > 8 and Q("2.829")+Q(".005") < Q("2.84")
    assert Q("3.536")**2 > Q(25, 2)
    spin_error = Q(".04")+2*Q(".9")*Q(".002")*Q("2.84")
    assert spin_error < Q(".051")
    site = Q(".06")+Q(".005")+spin_error+(Q("3.536")+spin_error)*Q(".002")/Q(".9")
    assert site < Q(".124") and (site+Q(".16"))**2 < Q(81, 872)
    assert Q("2.122")**2 > Q(9, 2)
    spin_error3 = Q(".04")+Q(3, 5)*2*Q(".9")*Q(".002")*Q("2.84")
    site3 = Q(".065")+spin_error3+(Q("2.122")+spin_error3)*Q(".002")/Q(".9")
    assert site3+Q(".16") < Q(".276")
    print("Total site error below 0.284 (disk) and 0.276 (rim-weighted), in speed units")
    # Time in R model units, radius normalized to one.
    speed = Q(1, 10000)
    assert Q(".06")+Q("2.84")+Q(".20") == Q("3.1")
    assert Q(".001")+Q(".06")*speed*13+Q("3.1")*speed*Q(".002") < Q(".002")
    assert (f+B("3.9")+B("14.0926")).hi < Q("18.66")
    assert Q(".002")+Q("3.1")*speed*Q("18.66") < Q(".008")
    assert Q(".01")+Q(".90") < 1
    assert Q(".008")+Q(".10") < 1
    print("Centre offset below 0.002 radii during drive, below 0.008 through read")


def mechanics():
    """Finite drives, analytic rigid motion in the fixed b0,b1 axes.
    Set mass and radius to one. The opening is at the origin.
    """
    gate, speed, arm, a = .002, .0001, .9, log(4)
    mean = 1/a-gate/expm1(a*gate)  # mean time under normalized exponential force
    assert 0 < mean < gate
    axes = (1+0j, 1j, -1+0j, -1j)
    samples = [arm*(1+1j)*axis/sqrt(2) for axis in axes]
    count = 0
    for signs, shifts in product(product(SIGNS, repeat=3), product((-.001, .001), repeat=3)):
        u = complex(*translation([s*exp(a*e) for s, e in zip(signs, shifts)]))
        for spin, inertia in ((5, .5), (3, 5/6)):
            target = readings(sites(translation(signs), spin))
            for offset, moving, rotating in product(axes, axes, SIGNS):
                v0 = .06*speed*moving
                c0 = .001*offset+v0*(11.3+CC["F"]+1)
                centre = c0+gate*v0+speed*u*(gate-mean)
                assert abs(centre) < .002
                # Translation due to the drive stays parallel to its impulse,
                # so its moment about the moving centre cancels exactly.
                cross = ((c0+mean*v0).conjugate()*u).imag
                omega = .04*speed*rotating/arm+speed*(.5*5/(sqrt(2)*arm)-cross)/inertia
                v = [v0/speed+u+1j*(omega/speed)*(site-centre) for site in samples]
                assert readings([(t.real, t.imag) for t in v]) == target
                observed = [t+.16*axes[(i+rotating) % 4] for i, t in enumerate(v)]
                assert readings([(t.real, t.imag) for t in observed]) == target
                count += 1
    print(f"Finite rigid motion: {count} cases with offset, drift, spin and sensor errors")


def simulate(words):
    """Use cell.py for the launch and terminal cells. Mechanical model is analytical."""
    Cell = run_path(str(RC["CELL"]))["Cell"]
    a, f, eps, d = log(4), CC["F"], .005, 11.3
    cells = {}
    for sign, shift in product(SIGNS, (-.001, 0., .001)):
        c = Cell([log(v) for v in (.3, 1.2, .3)])
        arrival = d-sign*eps+shift
        CC["triple"](c, arrival)
        c.run_to(d+f+1.01)
        assert len(c.fires) == 1 and c.minE > 0
        RC["near"](c.fires[0], arrival+f)
        cells[sign, shift] = c
    # A fourth cell at the late reference date gives the common torque profile.
    reference = Cell([log(v) for v in (.3, 1.2, .3)])
    CC["triple"](reference, d+eps)
    reference.run_to(d+f+1.01)
    assert len(reference.fires) == 1
    n = 0
    observed_words = set()
    for signs in product(SIGNS, repeat=3):
        for shifts in product((-.001, 0., .001), repeat=3):
            for u in (-.002, 0., .002):
                t = d+f+1+u
                unit = reference.fire_current(t)
                RC['near'](unit, a*exp(-a*(1-eps+u)))
                drives = []
                for sign, shift in zip(signs, shifts):
                    c = cells[sign, shift]
                    direct = c.fire_current(t)
                    delayed = exp(-a*(1-2*eps))*c.fire_current(t-1)
                    assert (direct > 0) != (delayed > 0)
                    measured = (delayed-direct)/unit
                    RC["near"](measured, sign*exp(a*shift))
                    drives.append(measured)
                speed = translation(drives)
                for spin in (5, 3):
                    observed = readings(sites(speed, spin))
                    assert observed == readings(sites(translation(signs), spin))
                    observed_words.add(observed)
                n += 1
    print(f"Native pulse samples: {n} combinations of three delays, errors and dates")
    assert observed_words == words
    qualifier = CC["prepare"](CC["instrument"](Cell))
    for j in range(4):
        CC["close"](CC["loop"](qualifier, j, []), 0)
    print("All 4 full-transmission qualification trains reached six firings")
    proto = RC["prepared"](Cell)
    channels = {}
    for s in SIGNS:
        times = FA["live_outputs"](proto, s, .002)
        channels[s] = [key for key, t in times.items() if t <= 14.092]
        assert channels[s] == [(s, s)]
    for word in observed_words:
        assert tuple(channels[s][0][0] for s in word) == word
    assert len(words) == 9
    print("Fixed terminal skew +0.002: all 9 words across both bodies retained")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--cell", action="store_true", help="include the repository simulator")
    args = ap.parse_args()
    words = geometry()
    bounds()
    mechanics()
    if args.cell:
        simulate(words)
