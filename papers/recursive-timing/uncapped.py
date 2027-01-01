"""A triangle continuation whose plasticity stops strictly below the caps.

Labels 0,1,2 are L,S,M. The first routing is 001 and every later one
is 011, with 0 sending the shorter delay to the next cyclic index.
All bounds use rational intervals. Displayed endpoints round outwards.
"""
from fractions import Fraction as Q
from itertools import product


class I:
    """Closed interval with exact endpoints."""
    def __init__(self, lo, hi=None):
        self.lo = Q(lo)
        self.hi = Q(hi) if hi is not None else self.lo
        assert self.lo <= self.hi

    def __add__(self, b):
        b = interval(b)
        return I(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-interval(b))

    def __mul__(self, b):
        b = interval(b)
        p = [i*j for i, j in product((self.lo, self.hi), (b.lo, b.hi))]
        return I(min(p), max(p))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = interval(b)
        assert b.lo > 0
        return self * I(1/b.hi, 1/b.lo)

    def inside(self, l, r):
        return Q(l) < self.lo and self.hi < Q(r)

    def display(self):
        def fixed(n):
            return f"{'-' if n < 0 else ''}{abs(n)//10**7}.{abs(n)%10**7:07d}"
        return f"[{fixed(self.lo*10**7//1)}, {fixed(-((-self.hi*10**7)//1))}]"


def interval(x):
    return x if isinstance(x, I) else I(x)


def exp_bound(x, upper):
    # Round the argument out, then use the positive exponential series.
    # After term 56 the first omitted ratio and all later ones are < 1/2.
    scale = 10**20
    n = -((-x*scale)//1) if upper else (x*scale)//1
    t = Q(abs(n), scale)
    assert t < 8
    term = total = Q(1)
    for k in range(1, 57):
        term *= t/k
        total += term
    if upper != (x < 0):
        total += 2*term*t/57
    value = 1/total if x < 0 else total
    return Q(-((-value*scale)//1) if upper else (value*scale)//1, scale)


def exp(x):
    return I(exp_bound(x.lo, False), exp_bound(x.hi, True))


def bracket(func, target, center, places):
    """Check proposed bounds by substitution into an increasing function."""
    m, e = Q(center), Q(1, 10**places)
    assert func(I(m-e)).hi < Q(target) < func(I(m+e)).lo
    return I(m-e, m+e)


a = bracket(exp, 4, '1.386294361119891', 15)
k = I('.5')
log_ratio = bracket(exp, '2.5', '.916290731874155', 15)
mark = I('.02')/bracket(exp, '1.25', '.223143551314210', 15) - '.06'
g = I('1.5')
G = g*exp(I('.6'))
gap = I('.2')
short, long = I('11.2'), I('11.4')


def h(t):
    assert t.inside(0, 1)
    return a/(a-k)*(exp(-k*t)-exp(-a*t))


def initial(d, e):
    """Reopening and free excess at t after the first two protected MARKs."""
    r = (I('.08')+log_ratio+I('.1')*(d+e+2*mark))/'.28'
    assert r.lo > (e+'.04').hi and r.hi < (d+1).lo

    def free(t):
        result = I(0)
        for s in (d, e):
            end = I(min(t.lo, s.lo+1), min(t.hi, s.hi+1))
            result += g*exp(-a*(r-s))*h(end-r)*exp(-k*(t-end))
        return result
    return free


def pair(gain, skew, center, places):
    """Firing age measured from the first of two arrivals at rest."""
    assert skew.lo > 0
    return bracket(lambda t: gain*(h(t)+h(t-skew)), '.9', center, places)


def start():
    # The first short deliveries go to S,S,M. A single cell L fires.
    xs = initial(short, short)(short+1)
    xm = initial(short, long)(long+1)
    assert max(xs.hi, xm.hi) < Q('.9') and (g*a/4).lo > Q('.45')
    f = bracket(initial(long, long), '.9', '12.29835068', 7)
    assert f.hi < Q('12.3')
    # Both earlier misses receive full ERROR doses. The next arrivals
    # from L see decaying residuals. Their arrival and expiry dates differ
    # by 11.2 - 12.2 = 11.4 - 12.4 = -1 relative to f.
    def single(x, center):
        return bracket(lambda t: G*h(t)+x*exp(-k*(f-1+t)), '.9', center, 9)
    u = single(xs, '.3188944242')
    v = single(xm, '.3188561027')
    delta = gap+v-u
    p = bracket(lambda t: G*h(t), '.9', '.32019629157', 10)
    # First complete round. L hears S early, M late. S and M each
    # hear the other alone. All three are back at rest before arrival.
    w = pair(g, gap+delta, '.523874112', 8)
    assert (w-gap-delta).lo > Q('.04') and p.lo > Q('.04')
    return w-p-gap, delta-gap


def step(x, y, centers, places, partial=False):
    # Under 011 the first arrivals at L,S,M are sent by S,M,S with
    # delays short, short, long. Each receives both pulses before firing.
    skews = (gap-y, x, x-y)
    times = [pair(gain, d, c, places)
             for gain, d, c in zip((g, G, G), skews, centers)]
    for i, (t, d) in enumerate(zip(times, skews)):
        age = t-d
        if partial and i == 2:
            assert age.inside('.02', '.04')  # one partial MARK at M
        else:
            assert age.inside('.04', 1)
    l, s, m = times
    return l-gap-m, s-gap-y-m


def main():
    # After firing, protection lasts between 1.83 and 4.28 time units.
    # In a complete round all inputs precede firing, so ERROR is protected.
    # Round spread < .31 and minimum delay 11.2 ensure a fresh start.
    assert (1+log_ratio/'1.1').lo > Q('1.83') and (1+log_ratio/'.28').hi < Q('4.28')
    assert G.hi < 4
    # h'' is negative throughout [0,1], and h'(1) is positive.
    assert (a*a/4-k*k).lo > 0 and (a/4-k*exp(-k)).lo > 0
    x, y = start()
    assert x.inside(0, '.1') and y.inside('-.21', 0)
    print("Round    L-M                          S-M                         L-S")
    print(1, x.display(), y.display(), (x-y).display())
    rows = [('.392206727', '.136626487', '.136645718'),
            ('.523887754', '.163333625', '.278731138'),
            ('.465693868', '.157870464', '.221480082')]
    for j, row in enumerate(rows, 2):
        x, y = step(x, y, row, 9-j, partial=(j == 3))
        assert x.inside(0, '.1') and y.inside('-.21', 0)
        print(j, x.display(), y.display(), (x-y).display())

    cx, cy = I('.046'), I('-.139')
    for error in (x-cx, y-cy, x-y-(cx-cy)):
        assert error.inside('-.02', '.02')
    # In the radius-.02 span ball all three skews are positive.
    # The largest weak skew is .359 and the largest strong skew is .205.
    for gain, largest in ((g, I('.359')), (G, I('.205'))):
        assert (gain*(h(largest+'.04')+h(I('.04')))).hi < Q('.9')
    assert (g*(h(k)+h(k-'.359'))).lo > Q('.9')
    # h' decreases on [0,.5]. Thus both incoming derivatives of a firing
    # date are at least 1/4. Each pair of rows shares a source.
    ratio = (a*exp(-a*k)-k*exp(-k*k))/(a-k)
    assert ratio.lo > Q(1, 3)
    x, y = step(cx, cy, ('.481559842', '.158311304', '.235785419'), 8)
    for error in (x-cx, y-cy, x-y-(cx-cy)):
        assert error.inside('-.00076', '.00076')
    assert Q('.75')*Q('.02')+Q('.00076') < Q('.02')
    print("Center image", x.display(), y.display(), (x-y).display())
    print("Round 4 inside the invariant ball, radius 0.02 in span")
    print("Contraction at most 3/4, center displacement below 0.00076")
    print("One partial recovery dose after the initial exchange, no later writes")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
