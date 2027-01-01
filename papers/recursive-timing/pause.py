"""Stop every transmission and restart with the same signal.

Standard library for the analytic checks. Optional --cell uses the unmodified
simulator from PR 175 and requires NumPy and SciPy. See README.md.
"""
from argparse import ArgumentParser
from math import exp, log
from pathlib import Path
from runpy import run_path

A = log(4)
K = log(2.5)
LM = log(1.25)/.02
LE = A/.15
MU = .02 + 1/LM - .08
G = .3*exp(1.8)
SPLIT = .2
CUT = 5.25


def h(t):
    return A/(A-.5)*(exp(-t/2)-exp(-A*t))


def latency(g, skew=None):
    """Time to fire from rest, with a second equally strong input if requested."""
    def excess(t):
        return g*(h(t)+(h(t-skew) if skew is not None and t > skew else 0))
    left, right = 0., 1.
    assert excess(right) > .9
    for _ in range(60):
        m = (left+right)/2
        if excess(m) < .9:
            left = m
        else:
            right = m
    return right


def age(u):
    return (K+.18*(1-u)+.1*MU)/.28


def change(v):
    start = max(1.10, min(1.25, v))
    return .8*(exp(-LE*(start-1.10))-.25)


def calibrate():
    g = .9/h(latency(2)-SPLIT)
    z = log(g/2)
    assert 0 < z < .6 and g < 4
    v = 1.10-log(.25+z/.8)/LE
    return 1+(K+.1*MU-.28*v)/.18-SPLIT


D = calibrate()


def written(u):
    return 2*exp(change(age(u)))


def decoded(d, gap):
    return latency(written(d-gap))-latency(written(d+gap))


def block_time(target):
    """Time when the developing trace first supports a specified restart gap."""
    increment = log(.9/(2*h(latency(2)-target)))
    e = exp(-LE*(age(D+SPLIT)-1.10))-increment/.8
    return D+.1+1.10-log(e)/LE


def analytic():
    assert D+.1+1 < CUT < D+.1+age(D+.2)
    assert 1.10 < age(D+.2) < 1.25 < age(D)
    assert D-.2 > 1 and D+.2+.04 < 1+K/.18
    assert D+.1+1.25 < 7 and 1+K/.28 < 4.28
    assert .04 < latency(written(D+.2)) < latency(2) < 1
    assert .04 < latency(G) < 1
    assert abs(decoded(D,.2)-.2) < 1e-12
    cutoff = 1+(K+.1*MU-.28*1.25)/.18-D
    print(f"Echo delay {D:.12f}, first distinguishable gaps strictly above {cutoff:.9f}")
    print(f"Last raw expiry {D+1.1:.9f}, cut {CUT:.2f}")
    print(f"First write {D+.1+age(D+.2):.9f}, end of write {D+.1+1.25:.9f}")
    print(f"Stored gain {written(D+.2):.9f}, ordinary gain {G:.9f}")
    print(f"Read latencies {latency(written(D+.2)):.9f} and {latency(2):.9f}")
    print(f"Freeze date to recover gap .10   {block_time(.10):.9f}")
    assert 5.366 < block_time(.10) < 5.424
    # Independent echo delays in [4.08,4.13], either ordering of the leading cell.
    # For |gap| <= .02 there is no gain write. For .18 to .22 only one port writes.
    assert age(4.13+.02) > 1.25
    assert 1.10 < age(4.13+.22) < age(4.08+.18) < 1.25
    assert 4.13+.11+1 < CUT < 4.08+.11+age(4.08+.22)
    lower = latency(2)-latency(written(4.08+.18))
    upper = latency(2)-latency(written(4.13+.22))
    assert .126 < lower <= upper < .251
    print(f"Perturbed high gaps recover in [{lower:.8f}, {upper:.8f}] to rounding")
    print("Echo delay    restored gap from .20")
    for d in (D-.02, D, D+.02):
        assert d+.1+1 < CUT < d+.1+age(d+.2)
        assert age(d) > 1.25 and 1.1 < age(d+.2) < 1.25
        assert .172 < decoded(d,.2) < .228 and abs(decoded(d,0)) < 1e-12
        print(f"{d:.9f}   {decoded(d,.2):.9f}")
    q, p = (latency(g,.2) for g in (1.5, 1.5*exp(.6)))
    assert .24 < p < q < .4
    # On the first triangle relaunch the residual can shift the two dates.
    slope = A/(A-.5)*(A*exp(-A*.2)-.5*exp(-.1))
    assert 4*h(.2) > .9 and 4*slope > 3.7
    assert .9*exp(-.5*(30-.2-12.4)) < .00015 < .00005*3.7
    assert 1.5*exp(.6)*(h(.24005)+h(.04)) < .873
    assert 1.5*(h(.5)+h(.29995)) > .9
    print(f"Triangle latencies {q:.9f} and {p:.9f}, spread {q-p:.9f}")


def close(x, y, tol=1e-7):
    assert abs(x-y) < tol, (x, y)


def deliver(c, port, time):
    c.deliver(port, time)
    close(c.t, time, 1e-8)


def advance(cells, t):
    for c in cells:
        c.run_to(t)
        assert c.minE > 0


def rest(cells):
    for c in cells:
        assert c.P == 0 and not any(c.H) and all(t is None for t in c.pulse)
        close(c.y[0], .1)
        assert c.fire_current(c.t) == 0


def fire(cells, port, times, count=1):
    previous = [len(c.fires) for c in cells]
    assert min(times) > max(c.t for c in cells)-1e-9
    for c, t in zip(cells, times):
        deliver(c, port, t)
    advance(cells, max(times)+1.5)
    assert all(len(c.fires) == m+count for c, m in zip(cells, previous))
    return tuple(c.fires[-1] for c in cells)


def feed(f, delay=11.3):
    return (f[1]+delay, f[0]+delay)


def pair(Cell, gap, wait, mode='echo', delay=D, cycles=1, freeze=None):
    # Both cells start with the same settings. Only port 0 receives the
    # subcritical reciprocal pulses. Port 1 is unused until the one-shot echo.
    cells = [Cell([log(.3), log(2), log(4)]) for _ in range(2)]
    for j in range(4):
        f = fire(cells, 2, (30.*j,)*2)
        close(f[0], f[1])
        if j != 3:
            fire(cells, 0, feed(f), 0)
    f = fire(cells, 0, (f[1]+11.3-gap/2, f[0]+11.3+gap/2))
    close(f[1]-f[0], gap)
    mean = sum(f)/2
    pending = list(feed(f))
    if mode != 'absent':
        # No controller sees the lag. Each firing supplies one extra copy.
        for c, t in zip(cells, feed(f, delay)):
            deliver(c, 1, t)
    advance(cells, mean+CUT)
    assert min(pending) > mean+CUT
    pending.clear()
    for c in cells:
        assert c.P != 0 and all(t is None for t in c.pulse)
        assert c.fire_current(c.t) == 0 and len(c.fires) == 5
        close(exp(c.z[1]), 2)
        close(c.b, .18 if mode == 'absent' else .28)
        if mode == 'block':
            # Suppress the gain write only from the cut to the end of recovery.
            c.zcap[1] = True
    if freeze is not None:
        assert mode == 'echo' and gap == .2 and delay == D
        advance(cells, mean+freeze)
        for c in cells:
            c.zcap[1] = True
    advance(cells, mean+7)
    rest(cells)
    gains = [exp(c.z[1]) for c in cells]
    expected = [written(delay+gap), written(delay-gap)] if mode == 'echo' else [2., 2.]
    if freeze is not None:
        expected[0] = 2*exp(max(0., change(age(D+.2))-change(freeze-D-.1)))
    for c, g, target in zip(cells, gains, expected):
        close(g, target)
        close(exp(c.z[0]), G)
        c.zcap[1] = False
        assert len(c.fires) == 5
    predicted = latency(expected[1])-latency(expected[0])
    wake = mean+7+wait
    result = []
    for _ in range(cycles):
        before = [len(c.fires) for c in cells]
        advance(cells, wake)
        assert not pending and before == [len(c.fires) for c in cells]
        rest(cells)
        # One common signal. No phase, gain, or history is supplied at readout.
        f = fire(cells, 1, (wake, wake))
        close(f[1]-f[0], predicted)
        result.append(abs(f[1]-f[0]))
        for _ in range(4):
            old = f
            f = fire(cells, 0, feed(old))
            close(f[1]-f[0], old[0]-old[1])
            for c, g in zip(cells, expected):
                close(exp(c.z[0]), G)
                close(exp(c.z[1]), g)
        pending = list(feed(f))
        advance(cells, sum(f)/2+2)
        assert min(pending) > cells[0].t
        pending.clear()
        wake = sum(f)/2+7+wait
    return result


def triangle(Cell, bits):
    # PR 175 protocol. Port assignment agrees with onset.py. Use 000 on
    # every relaunch and stop all copies 15 units after each trigger.
    cells = [Cell([log(1.5), log(1.5), log(4)]) for _ in range(3)]
    def wave(f, routing):
        queue = []
        for i, t in enumerate(f):
            for side in (0, 1):
                j = (i+side+1)%3
                port = (i-j)%3-1
                queue.append((t+(11.2 if side == routing[i] else 11.4), j, port))
        return sorted(queue)
    high = 1.5*exp(.6)
    rates = [1.5, high, high] if sum(bits) else [high]*3
    spreads = []
    for idx, t in enumerate((0., 30., 60., 120., 420.)):
        advance(cells, t)
        if idx >= 2:
            rest(cells)
        f = fire(cells, 2, (t,)*3)
        assert max(f)-min(f) < .00005
        n = [len(c.fires) for c in cells]
        for arrival, j, port in wave(f, bits if idx == 0 else (0,0,0)):
            deliver(cells[j], port, arrival)
        advance(cells, t+15)
        pending = []
        for j, c in enumerate(cells):
            m = len(c.fires)-n[j]
            assert m == (int(j == 0 and sum(bits)>0) if idx == 0 else 1)
            if m:
                pending.extend([(c.fires[-1]+11.2), (c.fires[-1]+11.4)])
            for z in c.z[:2]:
                close(exp(z), rates[j])
            close(c.b, .28)
        if idx:
            assert len(pending) == 6 and min(pending)>t+15
            dates = [c.fires[-1] for c in cells]
            spreads.append(max(dates)-min(dates))
            if idx >= 2:
                close(spreads[-1], latency(min(rates),.2)-latency(max(rates),.2))
        pending.clear()
    return spreads


def native(path):
    Cell = run_path(str(path))['Cell']
    print("After deleting both pending pulses, same simultaneous restart")
    for mode in ('absent','block','echo'):
        row = [pair(Cell, s, 30, mode)[0] for s in (0., .2, -.2)]
        print(f"{mode:7}  "+' '.join(f"{z:.9f}" for z in row))
    for w in (0, 30, 300):
        for s in (0., .2):
            row = pair(Cell, s, w, cycles=3)
            print(f"Wait {w:3}   in {s:.2f}   "+' '.join(f"{z:.9f}" for z in row))
    for d in (D-.02, D+.02):
        for s in (0., .2):
            pair(Cell, s, 0, delay=d)
    for d in (4.08, 4.13):
        for s in (.02, .18, .22):
            pair(Cell, s, 0, delay=d)
    for target in (.05, .10, .15):
        stop = block_time(target)
        measured = pair(Cell, .2, 0, freeze=stop)[0]
        close(measured, target)
        print(f"Block writes at {stop:.9f}   recovered gap {measured:.9f}")
    for s in (.04, .05, .1, .15):
        pair(Cell, s, 0)
    print("Echo delay variations and four intermediate gaps checked")
    for bits in ((0,0,0),(0,0,1)):
        intervals = triangle(Cell, bits)
        print(f"Triangle {bits}  "+' '.join(f"{z:.9f}" for z in intervals))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    opt = ArgumentParser(description=__doc__)
    opt.add_argument('--cell', type=Path, help='path to the local repository simulator')
    args = opt.parse_args()
    analytic()
    if args.cell:
        native(args.cell)
