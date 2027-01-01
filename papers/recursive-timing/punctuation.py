"""One simultaneous launch and independent fluctuations on ordinary links.

Standard library for the scalar checks. Supply --cell PATH to run the nominal
simulator with NumPy and SciPy. Only the experimenter records firing times.
"""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
from math import exp, log, comb, ceil
from runpy import run_path

D, EPS, ECHO = 11.3, .005, .55
A, K, LE = log(4), log(2.5), log(4)/.15
SIGNS = (-1, 1)


def h(t):
    return A/(A-.5)*(exp(-t/2)-exp(-A*t))


def latency(g):
    lo, hi = 0., 1.
    assert g*h(hi) > .9
    for _ in range(60):
        m = (lo+hi)/2
        if g*h(m) < .9:
            lo = m
        else:
            hi = m
    return hi


def rate(n):
    return min(.18+.1*n, 1.1)


def opening(n):
    return 1+K/rate(n)


def boundary(n):
    return opening(n)-ECHO-1.25


def dose(n, gap):
    v = opening(n)-ECHO-gap
    return .8*(exp(-LE*(max(1.10, min(1.25, v))-1.10))-.25)


W = dose(10, .04)
PERIOD = D+latency(2)


def near(x, y, tol=1e-7):
    assert abs(x-y) < tol, (x, y)


def gap(gains):
    return abs(latency(gains[0])-latency(gains[1]))


def stopping():
    assert ECHO-.22 > 0 and ECHO+.22+.04 < 1 and ECHO+.22+1 < opening(10)
    assert opening(0) < D-EPS-.22 and .04 < latency(2) < 1
    assert boundary(8) > .08 and .04 < boundary(9) < .05
    assert .03 < boundary(10) < .04
    print("Round    recovery    critical gap")
    for n in (0, 8, 9, 10):
        print(f"{n:5}    {rate(n):.2f}        {boundary(n):.12f}")
    for step in (.0098, .0102):
        assert ECHO+22*step+1 < opening(10)
        assert 4*step < boundary(9) < 5*step
        assert 3*step < boundary(10) < 4*step
        assert 0 < dose(9,5*step) < dose(10,4*step)
    # Exact survival counts over all four directed choices at each return.
    counts = {0: 1}
    mean = Fraction(9)
    for n in range(1, 23):
        new = {}
        for j, count in counts.items():
            for step in (-1, 0, 0, 1):
                k = j+step
                if .01*abs(k) < boundary(n):
                    new[k] = new.get(k, 0)+count
        counts = new
        alive = Fraction(sum(counts.values()), 4**n)
        if n == 9:
            mean += alive
        if n == 10:
            mean += sum(Fraction(c*2*(16-j*j), 4**n) for j,c in counts.items())
        if n in (8, 9, 10, 14, 18, 22):
            print(f"P(first write by {n:2}) = {1-alive} = {float(1-alive):.10f}")
    assert mean == Fraction(541567, 16384)
    print(f"Expected first writing round = {mean} = {float(mean):.10f}")
    for m in (1, 4, 11, 33):
        u = lambda j: 2*(m*m-j*j)
        for j in range(1-m, m):
            assert 4*u(j) == 4+u(j-1)+2*u(j)+u(j+1)
        assert u(-m) == u(m) == 0


def earliest():
    # State is height, completed writing excursions (at most two needed),
    # and whether the current excursion has written.
    states = {(0, 0, False): 1}
    first_two = first_sync = None
    for n in range(1, 23):
        nxt = {}
        for (height, done, live), multiplicity in states.items():
            for step in (-1, 0, 0, 1):
                j = abs(height+step)
                active = live or .01*j > boundary(n)
                complete = min(2, done+int(active and j == 0))
                state = (j, complete, active and j > 0)
                nxt[state] = nxt.get(state, 0)+multiplicity
        assert sum(nxt.values()) == 4**n
        states = nxt
        if first_two is None and any(done+live >= 2 for _,done,live in states):
            first_two = n
        if first_sync is None and (0,2,False) in states:
            first_sync = n
    assert (first_two, first_sync) == (18, 22)
    assert states[(0,2,False)] == 4*comb(20,14)
    print("Earliest second writing excursion 18, first possible joint return 22")
    print("Paths with two completed writing excursions at round 22:",
          states[(0,2,False)], "of", 4**22)


def excursion(s):
    # Realised link signs, used only for the two example excursions.
    return [(s*v,-s*v) for v in (1,-1,1,-1,-1,1,-1,1)]


PREFIX = [(s,s) for s in (1,-1)*3]


def choices(s, t):
    return PREFIX+excursion(s)+excursion(t)


def predict(path, skip=()):
    x, centre = 0, 0.
    z = [0., 0.]
    rows = []
    for n, (r, s) in enumerate([(0,0)]+path):
        if n:
            x = -x+(r-s)//2
            centre += PERIOD+EPS*(r+s)/2
        assert abs(x) <= 22
        if n not in skip:
            for i, lag in enumerate((.01*x,-.01*x)):
                z[i] = min(log(2), z[i]+dose(n,lag))
        rows.append(((centre-.005*x, centre+.005*x), tuple(2*exp(v) for v in z)))
    return rows


def witness():
    print(f"One write {W:.12f}, first cap at {ceil(log(2)/W)} identical writes")
    print("Signs      first gain   other gain   read gap")
    reference = predict(choices(1,1))
    for s, t in product(SIGNS, repeat=2):
        path = choices(s,t)
        assert [sum(link) for link in zip(*path)] == [0,0]
        rows = predict(path)
        assert all(sorted(f)==sorted(other) for (f,_),(other,_) in zip(rows, reference))
        gains = rows[-1][1]
        near(sum(log(g/2) for g in gains), 2*W)
        near(gap(gains), (latency(2)-latency(2*exp(2*W))) if s == t else 0)
        print(f"{s:+} {t:+}       {gains[0]:.9f}  {gains[1]:.9f}  {gap(gains):.9f}")
    for m in (1, 2, 30, 52, 104, 120):
        for k in (0, m//2, m):
            path = PREFIX+excursion(1)*k+excursion(-1)*(m-k)
            got = sorted(predict(path)[-1][1])
            want = sorted(2*exp(min(log(2),n*W)) for n in (k, m-k))
            for x,y in zip(got,want):
                near(x,y)
    assert ceil(log(2)/W)==52
    tails = 2*sum(comb(120,k) for k in range(52))
    print(f"Both capped after 120 conditioned excursions: {1-tails/2**120:.8f}")
    print(f"Final firing time from launch firing {22*PERIOD:.9f}")
    # The two excursion signs can be flipped independently.
    # This probability is for the exact example, including the first six steps.
    assert Fraction(4,4**22)==Fraction(1,2**42)
    assert 22*PERIOD+3 < 264 and 270+latency(2) < 22*PERIOD+D-EPS
    assert latency(2) < ECHO


def experiment(Cell, path, *, wait=0, skip=(), long_delay=None):
    """The first probe response is over before its own echo can arrive."""
    cells = [Cell([log(2)]*3) for _ in range(2)]
    expected = predict(path, skip)
    slow_queue = []
    observed = []

    def advance(t):
        for c in cells:
            c.run_to(t)
            assert c.minE > 0

    def send(port,times):
        for c,t in zip(cells,times):
            c.deliver(port,t)
            near(c.t,t)

    def recur(f):
        return (f[1]+D-EPS, f[0]+D+EPS)

    send(2,(0.,0.))
    origin = latency(2)
    advance(origin+.08)
    for n in range(len(path)+1):
        if n:
            send(0,pending)
            advance(max(pending)+latency(2)+.04)
        f = tuple(c.fires[-1] for c in cells)
        observed.append(tuple(sorted(f)))
        for c,t,want in zip(cells,f,expected[n][0]):
            assert len(c.fires) == n+1
            near(t-origin,want)
        if n < len(path):
            r,s = path[n]
            pending = (f[1]+D+EPS*s, f[0]+D+EPS*r)
        else:
            pending = recur(f)
        if long_delay is not None:
            slow_queue.append((f[1]+long_delay,f[0]+long_delay))
        send(1,(f[1]+ECHO,f[0]+ECHO))
        if n in skip:
            for c in cells:
                c.zcap[1] = True
        advance(max(f)+2.25)
        for c,want in zip(cells,expected[n][1]):
            if n in skip:
                c.zcap[1] = False
            near(c.b,rate(n))
            near(exp(c.z[1]),want)
            near(exp(c.z[0]),2)
            near(exp(c.z[2]),2)
            assert len(c.fires)==n+1 and not any(c.H)
    cut = origin+len(path)*PERIOD+3
    advance(cut)
    assert min(pending)>cut
    for c in cells:
        assert c.P==0 and not any(c.H) and all(t is None for t in c.pulse)
        near(c.y[0],.1)
    if long_delay is None:
        pending = ()
        cue = (cut+1+wait,)*2
        assert not slow_queue and not pending
    else:
        cue = slow_queue.pop(0)
        assert cut < min(cue) and max(cue)+.54 < min(min(pending),min(slow_queue[0]))
    send(1,cue)
    advance(max(cue)+.54)
    latencies = []
    for c,g,t in zip(cells,expected[-1][1],cue):
        assert len(c.fires)==len(path)+2
        near(c.fires[-1]-t,latency(g))
        latencies.append(c.fires[-1]-t)
    return observed, abs(latencies[0]-latencies[1])


def native(source):
    Cell = run_path(str(source))['Cell']
    # This input reaches the earliest possible write on round 9.
    path = [(v,-v) for v in (1,-1,1,-1,1,-1,1,-1,1)]+[(1,1)]*13
    common = [(1,1)]*22
    for moves in (path,common,[(1,-1),(-1,1)]*11):
        experiment(Cell,moves)
    print("Three controls: earliest write, no write, maximal spread at round 22")
    ref = None
    def trial(s,t,**kwargs):
        nonlocal ref
        movie, value = experiment(Cell,choices(s,t),**kwargs)
        if ref is None:
            ref = movie
        for a,b in zip(movie,ref):
            near(a[0],b[0])
            near(a[1],b[1])
        return value

    print("Native runs, 23 unordered firing pairs including launch checked each time")
    for wait in (0,30,300):
        row = [trial(s,t,wait=wait) for s,t in product(SIGNS, repeat=2)]
        print(f"Cut, wait {wait:3}:"," ".join(f"{z:.9f}" for z in row))
    for skip in ((10,), (18,), (10,18)):
        row = [trial(1,t,skip=skip) for t in SIGNS]
        near(*row)
        print(f"Block {str(skip):8}  {row[0]:.9f}  {row[1]:.9f}")
    for d in (264.,265.,270.):
        row = [trial(1,t,long_delay=d) for t in SIGNS]
        print(f"Internal read, delay {d:3.0f}:  {row[0]:.9f}  {row[1]:.9f}")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--cell', help='trusted local nominal cell simulator')
    args = ap.parse_args()
    stopping()
    earliest()
    witness()
    if args.cell:
        native(args.cell)

