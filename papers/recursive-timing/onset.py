"""First exchange in a triangle (floating point) and four-leaf starts (exact)."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, islice, product
from math import exp, log

from check import encode, join, read, rebuild

SHORT, LONG = 11.2, 11.4
G, B0, DB = 1.5, 0.08, 0.1
A, K = log(4), 0.5
L = log(5/4)/0.02
# Mean age of the MARK dose. Its density is proportional to exp(-L*t)
# from age 0.02 to age 0.04, with exp(-0.02*L) = 4/5.
MARK = 0.02 + 1/L - 4*0.02
CHOICES = tuple(product((0, 1), repeat=3))


def h(t):
    return A/(A-K) * (exp(-K*t) - exp(-A*t))


def reopen(writes):
    """Time from the common firing, for complete protected MARK doses."""
    # SLOW starts at 1. Each dose contributes DB*(r-d-MARK) to
    # the integral of b from 1 to r. The target integral is log(5/2).
    r = (B0 + log(2.5) + DB*sum(d + MARK for d in writes))/(B0 + DB*len(writes))
    assert all(1 < d and d+0.04 < r for d in writes)
    return r


def charge(arrivals, r, t):
    """Excess over rest if READY continues through the firing threshold."""
    if t <= r:
        return 0.0
    value = 0.0
    for d in arrivals:
        stop = min(t, d+1)
        if stop > r:
            value += G*exp(-A*(r-d))*h(stop-r)*exp(-K*(t-stop))
    return value


def response(arrivals, writes=None):
    """Return reopening time, free final excess and optional firing time."""
    r = reopen(arrivals if writes is None else writes)
    assert all(d < r for d in arrivals)
    end = max(arrivals)+1
    # At threshold the last pulse alone beats leakage until its expiry.
    # A downward recrossing is impossible. After expiry the excess decays.
    # A port's ERROR can change its gain only after its own pulse expires.
    assert G*A*exp(-A) > K*0.9
    x = charge(arrivals, r, end)
    if x < 0.9:
        return r, x, None
    lo, hi = r, end
    for _ in range(55):
        mid = (lo+hi)/2
        if charge(arrivals, r, mid) >= 0.9:
            hi = mid
        else:
            lo = mid
    return r, x, hi


def routes(i, bit):
    """One port per source. Only the assignment of delays changes."""
    for side in (0, 1):
        j = (i+1+side) % 3
        port = (i-j) % 3 - 1
        yield j, port, SHORT if side == bit else LONG


def pairs(bits):
    inbox = [{} for _ in range(3)]
    for i, bit in enumerate(bits):
        for j, port, delay in routes(i, bit):
            assert port not in inbox[j] and i != j
            inbox[j][port] = delay
    assert all(set(row) == {0, 1} for row in inbox)
    return [tuple(sorted(row.values())) for row in inbox]


def triangle():
    ss, sl, ll = (SHORT, SHORT), (SHORT, LONG), (LONG, LONG)
    print("Pair   reopening    free excess   first new firing")
    for name, ds in zip(("SS", "SL", "LL"), (ss, sl, ll)):
        r, x, f = response(ds)
        assert (f is not None) == (ds == ll)
        date = "-" if f is None else f"{f:.7f}"
        print(f"{name}     {r:.7f}   {x:.7f}     {date}")
    counts = Counter()
    for b in CHOICES:
        row = pairs(b)
        assert sorted(row) == ([sl]*3 if len(set(b)) == 1 else [ss, sl, ll])
        counts[sum(response(ds)[2] is not None for ds in row)] += 1
    assert counts == {0: 2, 1: 6}
    print("Eight first routings, two silent and six with one new firing")
    for ds, writes in [((LONG,), (LONG,)), (ll, ()), (ll, (LONG,))]:
        _, x, f = response(ds, writes)
        assert f is None
        print(f"Late pulses {len(ds)}, MARK doses {len(writes)}, free excess {x:.7f}")
    before, after = G*h(1), G*exp(0.6)*h(1)
    assert before < 0.9 < after
    assert 1 + log(2.5)/(B0+2*DB) < SHORT
    assert 1 + log(2.5)/1.1 - (LONG-SHORT) > 1
    print(f"Single pulse from rest before and after a gain dose {before:.7f} {after:.7f}")
    # Separate first-pair test. This finite grid does not certify a continuum.
    for name, (x, y) in zip(("SS", "SL", "LL"), (ss, sl, ll)):
        values = [response((x+i/1000, y+j/1000))[1]
                  for i, j in product(range(-10, 11), repeat=2)]
        assert all((v >= 0.9) == (name == "LL") for v in values)
        print(f"{name}   {len(values)} delay pairs   range {min(values):.7f} {max(values):.7f}")


def value(state):
    x, j = state
    return Fraction(x, 1 << j)


def merge(pool):
    """Indices count possible meetings. Local operands use only scalar order."""
    if len(pool) == 1:
        yield pool[0]
        return
    for i, j in combinations(range(len(pool)), 2):
        operands = sorted((pool[i], pool[j]), key=value, reverse=True)
        out = join(*operands)
        assert (value(out) > Fraction(25, 32)) == (len(pool) == 2)
        yield from merge([x for k, x in enumerate(pool) if k not in (i, j)] + [out])


def starts():
    expected = {Fraction(201, 256): (6, (2, 2, 1, 1, 2, 1, 1)),
                Fraction(225, 256): (12, (2, 2, 2, 1, 1, 1, 1))}
    counts = Counter(merge([encode("0")]*4))
    assert len(counts) == 2 and sum(counts.values()) == 18
    print("Paths   root      intervals       duration")
    for root, n in counts.items():
        gaps = tuple(islice(read(root), 7))
        assert (n, gaps) == expected[value(root)]
        assert sum(gaps) == 10
        x = root
        for _ in range(10):
            x = rebuild(read(x))
            assert x == root
        print(f"{n:5}   {value(root)}   {' '.join(map(str, gaps))}   {sum(gaps)}")
    x, y = counts
    assert [rebuild(read(z)) for z in (y, x)] == [y, x]
    assert [rebuild(iter(expected[value(x)][1])) for _ in (x, y)] == [x, x]
    print("Ten passes per root, root exchange and a forced common grouping checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    triangle()
    starts()
