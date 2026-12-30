#!/usr/bin/env python3
"""Endpoint certificates for bounded timestamp errors in the nominal six-cell model.

Run python3 -B timing.py. Only standard-library rational arithmetic is used.
The input to this check is the post-training state and slot law of the paper.
A date is measured from the start of its slot. Each spike is detected, but its
reported date has its own arbitrary error in the closed interval [-eps, eps].
There is no additional order information. Cells do not see measurement errors.

The analytical claim for arbitrary adaptive readers uses a common transcript
and the two consumable events per triple. This file checks the timing bounds,
the extrema for each of the 16 masks, and the proposed two-triple strategies.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

K = F(1, 2)
FIRE = F('.9')
ZERO = (F(0), F(0))
ONE = F(1)


def box(low, high):
    lo, hi = F(low), F(high)
    assert lo < hi
    return lo, hi


def report(label, bounds, digits):
    # Round outwards using exact integer arithmetic, even at decimal endpoints.
    scale = 10**digits
    low, high = bounds
    assert 0 < low < high
    def fmt(n):
        return f'{n // scale}.{n % scale:0{digits}d}'
    print(f'{label:24} ({fmt(low*scale // 1)}, {fmt(-(-high*scale // 1))})')


# log(4) = 4 atanh(1/3). Bound the omitted positive tail geometrically.
p = F(1, 3)
series = 4 * sum(p**j / j for j in range(1, 51, 2))
tail = 4 * p**51 / (51 * (1 - p*p))
a0, a1 = box('1.38629436111989061883446', '1.38629436111989061883447')
assert a0 < series < series + tail < a1


@lru_cache(None)
def decay(x):
    """Enclose exp(-x) by consecutive alternating sums, reducing x if needed."""
    assert 0 <= x <= 16
    if x > 2:
        lo, hi = decay(x / 8)
        return lo**8, hi**8
    term = total = ONE
    for j in range(1, 36):
        term *= -x / j
        total += term
    # Terms decrease beyond degree 2. Odd truncation is a lower bound.
    return total, total + term * (-x / 36)


@lru_cache(None)
def h(x):
    assert 0 < x <= 1
    lo = decay(K*x)[0] - decay(a0*x)[1]
    hi = decay(K*x)[1] - decay(a1*x)[0]
    assert lo > 0
    return a1 * lo / (a1-K), a0 * hi / (a0-K)


def gain(n, radius=F(0)):
    lo = decay(F('.6') * n + radius)[0]
    hi = decay(F('.6') * n - radius)[1]
    return F('.3') / hi, F('.3') / lo


W, H = gain(2), gain(3)


def crossing(bounds, arrivals, q=ZERO):
    """(gain interval, arrival interval) list. q is excess charge at slot start."""
    lo, hi = bounds
    assert all(lo - b > F('.04') and hi - a < 1 for _, (a, b) in arrivals)
    at_lo = q[1] * decay(K*lo)[1]
    at_hi = q[0] * decay(K*hi)[0]
    for g, (a, b) in arrivals:
        at_lo += g[1] * h(lo-a)[1]
        at_hi += g[0] * h(hi-b)[0]
    assert at_lo < FIRE < at_hi
    return bounds


def threshold(late, early):
    return (late[0]-early[1])/2, (late[1]-early[0])/2


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    # h is strictly concave and increasing up to age 1. The minimum
    # positive pulse slope dominates the decay of any admissible residual.
    assert a0**2/4 > K**2
    assert W[0] * (a0/4 - K*decay(K)[1]) > K * F('1e-6')
    assert W[1] * h(ONE)[1] < FIRE < H[0] * h(ONE)[0]
    u = crossing(box('.2196871025273305647', '.2196871025273305648'), [(H, ZERO)]*2)
    v = crossing(box('.6531803374858789438', '.6531803374858789439'), [(H, ZERO)])
    s = crossing(box('.3077986672212871479', '.3077986672212871481'), [(W, ZERO), (H, ZERO)])
    # A single weak pulse is the only possible write. A single upstream
    # line has the latest firing time v. Its pulse arrives at 1+v, stops
    # at 2+v and the charge then decays until time 32. The write starts
    # after pulse expiry. Idling can only decrease this residual.
    assert u[1] < v[0]
    q = tuple(W[i] * h(ONE)[i] * decay(K*(30-v[i]))[i] for i in (0, 1))
    assert 0 < q[0] < q[1] < F('1e-6')
    early = tuple(1+x for x in u)
    late = tuple(1+x for x in v)
    strong = [(H, early), (W, late)]
    weak = [(W, early), (H, late)]
    both = [(H, early), (H, late)]
    A = crossing(box('1.73053957746921215', '1.73053957746921217'), strong)
    B = crossing(box('1.85079152032341628', '1.85079152032341631'), weak)
    C = crossing(box('1.70414466113893493', '1.70414466113893496'), both)
    Cp = crossing(box('1.70414462954339011', '1.70414462954339014'), both, q)
    assert Cp[1] < C[0] < C[1] < A[0] < A[1] < B[0]
    e0, e1, e2 = (threshold(B, x) for x in (A, C, Cp))
    assert e0[1] < e1[0] < e1[1] < e2[0]
    for name, pair in [('u', u), ('v', v), ('f(W+H)', s), ('q*', q),
                       ('A', A), ('B', B), ('C', C), ('C*', Cp)]:
        report(name, pair, 20 if name == 'q*' else 16)
    for name, pair in [('e0 = (B-A)/2', e0), ('e1 = (B-C)/2', e1),
                       ('e2 = (B-C*)/2', e2), ('e2-e1', threshold(C, Cp))]:
        report(name, pair, 16)

    # For equal arrivals and isolated strong arrivals the same input mask
    # fixes the common arrival time. Bound age changes using the earliest
    # possible arrival and the largest possible residual simultaneously.
    for arrival in (early, late):
        l, r = arrival
        for age, n, margin in [(v, 1, F('.00000017')), (u, 2, F('.000000036'))]:
            crossing((l + age[0] - margin, r + age[1]),
                     [(H, arrival)]*n, (F(0), q[1]))
    iso = v[1] - v[0] + F('.00000017')
    sync = s[1] - u[0] + F('.000000036')
    assert iso < F('.000000171') and sync < F('.088112') < 2*e0[0]
    print('Isolated spread < 0.000000171, synchronous spread < 0.088112')

    # All no-write outputs for a fixed subset of a,b,c,d, with upstream
    # times fixed. At unequal arrivals they span {A,B} initially, {C,A,B}
    # at rest and [C*,C] union {A,B} allowing residuals. Same for U or V first.
    counts = dict(idle=0, isolated=0, synchronous=0, unequal=0)
    for a, b, c, d in product((0, 1), repeat=4):
        left, right = a+b, c+d
        if not (left or right):
            counts['idle'] += 1
        elif not (left and right):
            counts['isolated'] += 1
        elif left == right:
            counts['synchronous'] += 1
        else:
            counts['unequal'] += 1
            first = int(right > left)
            labels = {(0, 1): (B, A), (1, 0): (A, B), (1, 1): (C, C)}
            assert {value[first] for value in labels.values()} == {A, B, C}
    assert tuple(counts.values()) == (1, 6, 5, 4)
    print('Masks per triple:', counts)
    check_strategy()
    check_conversion()


def check_conversion():
    """Uniform sufficient condition with independent initial log-gain offsets.

    Assume the training certificate of the paper, with offsets at most .003.
    Apply S=(a,c) before Q=(acd,abc) on every call. Under H1 the first S
    consumes the left weak port; under H2 the right. Every later S fires
    both outputs. Q compares a two-strong-gain output against a weak-first
    output. Even a residual from S does not force any new write under Q.
    """
    jitter = F('.003')
    small, large = gain(2, jitter), gain(3, jitter)
    residue = (F(0), F('1e-6'))
    assert residue[1] + small[1]*h(ONE)[1] < FIRE < large[0]*h(ONE)[0]
    assert large[1] < 4
    assert small[1]*h(ONE)[1]*decay(K*(30-F('.659')))[1] < residue[1]
    u = crossing(box('.218', '.221'), [(large, ZERO)]*2, residue)
    v = crossing(box('.648', '.659'), [(large, ZERO)], residue)
    # Old lessons after a conversion may involve two perturbed strong
    # gains. Check synchronized masks with possible skew in upstream times.
    for dates in (u, v):
        same = tuple(1+x for x in dates)
        crossing((same[0]+F('.218'), same[1]+F('.221')),
                 [(large, same)]*2, residue)
        crossing((same[0]+F('.306'), same[1]+F('.310')),
                 [(large, same), (small, same)], residue)
        crossing((same[0]+F('.648'), same[1]+F('.659')),
                 [(large, same)], residue)
    early = tuple(1+x for x in u)
    late = tuple(1+x for x in v)
    b = crossing(box('1.844', '1.858'), [(small, early), (large, late)], residue)
    z = crossing(box('1.69905', '1.710'), [(large, early), (large, late)], residue)
    assert b[0] - z[1] == 2*F('.067')
    print('Initial log-gain offsets +/-0.003, S then Q: Z in (1.69905, 1.710),')
    print('weak first in (1.844, 1.858), race correct through error 0.067.')


def check_strategy():
    """Fresh reader in the narrow band [e1,e2). Verify every branch.

    The acd probe is applied to all triples at once. A low observation
    (reported t < B-eps) is impossible for Y, forced for fresh Z with q*,
    and optional for X or rested Z. If no low report occurs, test a alone
    from left to right and stop on the first silence. Only X can be spent.
    """
    for m in (1, 2, 3, 4):
        # States count remaining X triples and a pending maximum residual.
        states = {(m, False)}
        for request in range(1, 2*m+2):
            new = set()
            for left, fresh in states:
                new.add((left, False))  # low report, correct X
                if not fresh:           # a high report can be forced
                    if left:
                        new.add((left-1, True))  # silence ends this call
                    else:
                        assert request == 2*m+1  # would incorrectly answer Y
            if request == 2*m:
                assert (0, False) in new
            states = new
    print('Narrow-band protocol: first possible error at call 2m+1 for m=1..4')


if __name__ == '__main__':
    main()
