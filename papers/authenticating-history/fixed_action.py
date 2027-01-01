"""A fixed output window after physical qualification. Python 3.10+."""
from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from runpy import run_path
from math import exp

HERE = Path(__file__).resolve().parent
RC = run_path(str(HERE / "random_contact.py"))
CC = run_path(str(HERE / "contact_continuity.py"))
SIGNS = (-1, 1)


def enclosures():
    lib = run_path(str(HERE / "read_bounds.py"))
    B, E, a, drain, h, root = (lib[x] for x in ("Box", "exp", "a", "D", "h", "root"))
    f = root(lambda t: h(t)-B(".5"), ".66657325088078", ".66657325088079")
    period = B("1.95")+f
    gate = 3*period/4+5*period-B("3.9")+B(0, ".004")
    gate.inside("11.14529", "11.14930")
    assert gate.hi < Q("11.16") < Q("11.26") < Q("11.298")
    assert Q("14.0926")-gate.lo < Q("2.948")
    driver, G = B(".3")*E("1.8"), B("1.2")*E(".6")
    latency = root(lambda t: driver*h(t)-B(".9"), ".65318033748", ".65318033749")
    C = 1+drain/B("1.10")
    R = B("11.3")+latency+C
    R.inside("13.78617191", "13.78617192")
    ri = R+B("-.002", ".002")
    # Old pulses expire before new copies. All new slots cover the decision.
    assert (B("11.302")+latency+B("1.60")).hi < (ri-B(".19")).lo
    assert (ri-B(".55")).lo > Q("12.552")
    assert (ri-B(".19")).hi < Q("13.62") < ri.lo
    assert (ri+B(".45")).lo > Q("14.23")
    print("True qualification time in (11.14529, 11.14930)")
    print("All slots occupied from 13.62 through 14.23")

    p, rate = B(".010"), a/B(".15")
    H, J = (B(".3")+driver)*E(-a*B(".55")), E(-a*B(".19"))

    def tail(x):
        return B("1.85")-C+x

    def w(x):
        return (E(rate*tail(x))-1)/5

    tail(B("-.004", ".004")).inside(".013", ".022")
    assert (G*E(2*w(p))).hi < 4
    assert (H+J*G).lo > 0 and E(a-B(".5")).hi < (2*a).lo

    def bracket(r, x, low, high):
        initial = G*E(w(r))
        final = initial*E(w(x))
        scale = H+J*final
        correction = a*J*tail(x)*(final-initial)
        assert (scale*h(low)).hi < Q(".9")
        assert (scale*h(high)-correction).lo > Q(".9")
        return B(low, high)

    # Latencies are decreasing in both signed gaps. Replay the two extremes
    # and the innermost signs, then transfer endpoint bounds by monotonicity.
    rows = (("-.004", ".307802", ".308200", ".315148", ".316222"),
            ("-.001", ".306038", ".306645", ".317051", ".317833"),
            (".001", ".304840", ".305613", ".318297", ".318911"),
            (".004", ".303010", ".304072", ".320132", ".320535"))
    fast, slow = {}, {}
    for value, l, u, v, t in rows:
        z = B(value)
        fast[Q(value)] = R-z/2+bracket(p, z, l, u)
        slow[Q(value)] = R+z/2+bracket(-p, -z, v, t)
    low, high = Q(".001"), Q(".004")
    assert fast[high].lo > Q("14.08718")
    assert fast[low].hi < Q("14.09129")
    assert fast[-low].lo > Q("14.09270")
    assert fast[-high].hi < Q("14.09638")
    assert slow[-high].lo > Q("14.09931")
    assert slow[high].hi < Q("14.10872")
    assert Q("14.09129") < Q("14.0914") < Q("14.0926") < Q("14.09270")
    assert Q("14.10872") < Q("14.23")
    print("Winning FIRE before 14.09129, all others after 14.09270")
    print("One live output throughout [14.0914, 14.0926]")


def live_outputs(proto, s, x):
    """Run both copies of a view on the same pair of long arrivals."""
    origin = 210.
    driver_latency = RC["latency"](.3*exp(1.8))
    C = RC["C"]
    first = {}
    for rail in SIGNS:
        cells = [deepcopy(proto), deepcopy(proto)]
        for t, skew in ((origin+1, .010*s), (origin+11.30, rail*x)):
            for side, c in zip((1, -1), cells):
                c.deliver(2, t-side*skew/2)
                c.run_to(t+.75)
                RC["near"](c.fires[-1], t-side*skew/2+driver_latency)
            fa, fb = [c.fires[-1] for c in cells]
            for c, other in zip(cells, (fb, fa)):
                c.deliver(1, other+.6)
        for side, c in zip((1, -1), cells):
            long_time = origin+11.3-side*rail*x/2
            reopening = long_time+driver_latency+C
            for port, advance in ((0, .55), (2, .55), (1, .19)):
                c.deliver(port, reopening-advance)
                RC["near"](c.t, reopening-advance)
            c.run_to(origin+13.62)
            assert all(t is not None and t+1 > origin+14.23 for t in c.pulse)
            assert len(c.fires) == 13
            c.run_to(origin+14.12)
            assert c.minE > 0 and len(c.fires) == 14
            f = c.fires[-1]-origin
            first[rail, side] = f
            for t in (14.0914, 14.092, 14.0926):
                assert (c.fire_current(origin+t) > 0) == ((rail, side) == (s*(1 if x > 0 else -1), s))
    return first


def simulate():
    Cell = run_path(str(RC["CELL"]))["Cell"]
    base = RC["prepared"](Cell)
    n = 0
    for s, polarity in product(SIGNS, repeat=2):
        for m in (.001, .002, .003, .004):
            times = live_outputs(base, s, polarity*m)
            if (s, polarity, m) == (1, -1, .001):
                for key, onset in {(-1, 1): 14.09083469, (1, 1): 14.09296394,
                                   (1, -1): 14.10304742, (-1, -1): 14.10522450}.items():
                    RC["near"](times[key], onset)
            ranked = sorted(times.values())
            assert 14.08718 < ranked[0] < 14.09129
            assert 14.09270 < ranked[1] < 14.09638
            assert 14.09931 < ranked[2] <= ranked[3] < 14.10872
            n += 1
    print(f"Unmodified cell.py: {n} four-cell trials, {2*n} paired runs")
    # The independent qualification experiment. Select a late but successful
    # final firing with the public shutter in the last integration.
    proto = CC["prepare"](CC["instrument"](Cell))
    at = 3*CC["H"]+5*CC["P"]+CC["F"]-.00001
    schedules = ([], [(at, at+.002175)], [(at, at+.002176)])
    slips = [CC["loop"](proto, 3, gaps) for gaps in schedules]
    assert abs(slips[0]) < 4e-8 and .003998 < slips[1] < .004 < slips[2]
    print("Last train: clean and delayed qualifications, then one refusal")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--cell", action="store_true", help="include nominal ODE tests")
    args = ap.parse_args()
    enclosures()
    if args.cell:
        simulate()
