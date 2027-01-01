"""One common launch on a triangle with identical gains and delays.

Analytic checks use the standard library. The optional --cell runs use
the repository simulator, NumPy and SciPy. All reported dates are relative
to the common firing, except for ages measured from the first return.
"""
from argparse import ArgumentParser
from math import exp, log
from pathlib import Path
from runpy import run_path

A = log(4)
K = log(2.5)
LM = log(1.25)/.02
D = 11.3
CUT = 13
HIGH = 2*exp(.6)
U = -(.5 + log(exp(-A)+.9*(A-.5)/(4*A)))/(A-.5)


def h(t):
    return A/(A-.5)*(exp(-t/2)-exp(-A*t))


def latency(g):
    lo, hi = 0., 1.
    assert g*h(1) > .9
    for _ in range(60):
        m = (lo+hi)/2
        if g*h(m) < .9:
            lo = m
        else:
            hi = m
    return hi


def recovery(s, ports=2):
    """Recovery rate and pulse age at reopening if MARK writes stop at s."""
    assert .02 <= s <= .04
    r = exp(-LM*(s-.02))
    dose = ports*.5*(1-r)
    moment = (.02+1/LM)*dose - ports*.5*(s-.02)*r
    b = .08+dose
    u = (K+.08*(1-D)+moment)/b
    assert u > .04
    return b, u


def threshold():
    # At age U the integrated drain increases strictly in the stop age.
    lo, hi = .02, .04
    assert recovery(lo)[1] > U > recovery(hi)[1]
    for _ in range(60):
        m = (lo+hi)/2
        if recovery(m)[1] > U:
            lo = m
        else:
            hi = m
    return hi


S = threshold()


def excess(u, ports=2):
    return ports*2*exp(-A*u)*h(1-u) if u < 1 else 0.


def first(u):
    lag = u+latency(4*exp(-A*u))
    assert .04 < lag < 1
    return D+lag


def period(g):
    return D+latency(2*g)


def close(x, y, tol=1e-7):
    assert abs(x-y) < tol, (x, y)


def analytic():
    b, u = recovery(.04)
    _, one = recovery(.04, 1)
    close(b, .28)
    close(excess(U), .9, 1e-12)
    close(recovery(S)[1], U, 1e-12)
    assert excess(one, 1) < excess(one) < .9 < excess(u)
    assert recovery(.02)[1] > 1
    assert 1+K/recovery(S)[0] < D
    assert .04 < latency(2*HIGH) < latency(4) < latency(2) < 1
    print(f"Two returns, reopening age {u:.10f}, free excess {excess(u):.10f}")
    print(f"One return {excess(one, 1):.10f}, two returns with one MARK {excess(one):.10f}")
    print(f"First interval {first(u):.10f}, subsequent intervals {period(2):.10f}")
    print(f"Critical reopening age {U:.10f}, stop age {S:.10f}, time {D+S:.10f}")
    print(f"Critical recovery rate {recovery(S)[0]:.10f}")
    assert D+1.25 < CUT < 2*D
    assert .9*exp(-.5*(30-D-1))+2*h(.04) < .9
    print("Stop age       rate           free excess    new firing     restart period")
    for s in (S-.0001, S+.0001):
        rate, v = recovery(s)
        assert .04 < v < 1 and 1+K/rate < D
        assert (excess(v) > .9) == (s > S)
        new = f"{first(v):.10f}" if s > S else "-"
        g = 2 if s > S else HIGH
        print(f"{s:.10f}   {rate:.10f}   {excess(v):.10f}   {new:13}  {period(g):.10f}")


def run(Cell, stop=None, wait=0):
    cells = [Cell([log(2)]*3, b=.08) for _ in range(3)]

    def advance(t):
        for c in cells:
            c.run_to(t)
            assert c.minE > 0

    def send(events):
        for t, j, port in sorted(events):
            cells[j].deliver(port, t)
            close(cells[j].t, t)

    def wave():
        # One copy to each neighbour, one input port per source.
        times = [c.fires[-1] for c in cells]
        close(max(times), min(times))
        return [(t+D, (i+side+1)%3, side)
                for i, t in enumerate(times) for side in (0, 1)]

    def check(count, b, gain):
        for c in cells:
            assert len(c.fires) == count
            close(c.b, b)
            for z, g in zip(c.z, (gain, gain, 2)):
                close(exp(z), g)

    send([(0., i, 2) for i in range(3)])
    advance(2.)
    f = cells[0].fires[0]
    close(f, latency(2))
    check(1, .08, 2)
    send(wave())
    if stop is not None:
        advance(f+D+stop)
        for c in cells:
            assert c.P == 2 and c.H[:2] == [1, 1]
            c.bcap = True
        advance(f+D+.10)
        for c in cells:
            c.bcap = False
    rate, u = recovery(.04 if stop is None else stop)
    advance(f+CUT)
    relayed = u < U
    count = 1+int(relayed)
    gain = 2 if relayed else HIGH
    check(count, rate, gain)
    for c in cells:
        opening = next(t for t, kind, _ in c.log if kind == 'REOPEN')
        close(opening-f-D, u)
        if relayed:
            close(c.fires[1]-f, first(u))
    pending = wave() if relayed else []
    assert all(t > f+CUT for t, _, _ in pending)
    if stop is not None:
        pending.clear()
        cue = f+30+wait
        advance(cue)
        check(count, rate, gain)
        for c in cells:
            # A missed pulse may leave a small residual above rest.
            assert c.P == 0 and not any(c.H) and all(t is None for t in c.pulse)
            assert abs(c.y[0]-.1) < .00015 and c.fire_current(c.t) == 0
        send([(cue, i, 2) for i in range(3)])
        advance(cue+2)
        count += 1
        check(count, rate, gain)
        assert all(.04 < c.fires[-1]-cue < 1 for c in cells)
        pending = wave()
    for _ in range(6):
        assert len(pending) == 6
        send(pending)
        advance(max(t for t, _, _ in pending)+2)
        count += 1
        check(count, rate, gain)
        for c in cells:
            close(c.fires[-1]-c.fires[-2], period(gain))
        pending = wave()
    return cells[0].fires[-1]-cells[0].fires[-2]


def native(path):
    Cell = run_path(str(path))['Cell']
    print(f"Intact triangle, six further intervals checked at {run(Cell):.10f}")
    print("Cut at 13, common launch at 30 plus wait, six intervals per restart")
    for wait in (0, 30, 300):
        row = [run(Cell, s, wait) for s in (S-.0001, S+.0001)]
        print(f"Wait {wait:3}   {row[0]:.10f}   {row[1]:.10f}")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    opt = ArgumentParser(description=__doc__)
    opt.add_argument('--cell', type=Path, help='path to the local repository simulator')
    args = opt.parse_args()
    analytic()
    if args.cell:
        native(args.cell)
