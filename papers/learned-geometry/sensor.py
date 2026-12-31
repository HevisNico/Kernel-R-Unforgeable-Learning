#!/usr/bin/env python3
"""One sensor and two silent memories per matching edge. Python 3.9+.

Run with the adjacent nominal sim.py. Analytic probabilities use a continuous
uniform offset. The independent event checks use deterministic samples and
exclude the exact tangency. One canonical pulse reaches the centre at zero,
then each side receives one pulse. A FIRE has one fixed unit-delay contact
to the central port of each of the two relays.
"""
from itertools import product
from math import cosh, exp, log, log1p

from sim import A, K, REST, Z0, FREE, W_MAX, Cell, h, require

EPS = 1.e-5
LO, HI = .59742, .59747
LINK = 1.
READ = 40.
CENTRE = (1,)
B = .6 * A / (A-K)
C = 1.2 * exp(K) * h(1.)
Y = log(.6 * A / (.9*K)) / A
ASTAR = .9 * A * exp(K*Y) / (A-K)


def coefficient(skew):
    """Two side pulses reach the cell at s-skew and s+skew."""
    return ASTAR * cosh(A*skew)**(K/A) - B * cosh(K*skew)


def threshold(s, skew=0.):
    return (coefficient(skew)*exp(K*s)-C)/EPS


def probability(s, skew=0.):
    t = threshold(s, skew)
    return max(0., min(1., (1.-t)/2.))


def gap(p, skew=0.):
    """Inverse in the transition band, including its two endpoints."""
    require(0 <= p <= 1, "invalid target")
    return (log(C/coefficient(skew)) + log1p(EPS*(1.-2.*p)/C))/K


def free(t, xi, left, right):
    """Free READY curve after central expiry and before either side expires."""
    require(1 <= t < 1+min(left,right), "outside the peak interval")
    q = REST+(C+EPS*xi)*exp(-K*t)+.3*(h(t-left)+h(t-right))
    slope = K*(REST-q)+.3*A*(exp(-A*(t-left))+exp(-A*(t-right)))
    return q, slope


def close(x, y, msg):
    require(abs(x-y) < 1.e-11, f"{msg}: {x} vs {y}")


def quiet(*unused):
    raise AssertionError("unexpected relay FIRE")


def trial(xi, s, skew=0.):
    """Drive the raw ports. Only a native FIRE can deliver a relay packet."""
    require(-1 <= xi <= 1, "offset out of bounds")
    require(LO-1e-14 <= s-abs(skew) <= s+abs(skew) <= HI+1e-14, "gap out of bounds")
    sensor = Cell("sensor", q=REST+EPS*xi)
    relays = [Cell("left"), Cell("right")]
    packets = []

    def emit(name, f):
        for relay in relays:
            packets.append((relay, f+LINK))

    now = 0.
    for t, ports in sorted([(0., CENTRE), (s-skew, (0,)), (s+skew, (2,))]):
        sensor.advance(now, t, emit)
        sensor.receive(t, ports, "common")
        now = t
    sensor.advance(now, READ, emit)
    for relay, t in packets:
        relay.receive(t, CENTRE, sensor.name)
        relay.advance(t, READ, quiet)
    if not packets:
        for relay in relays:
            relay.advance(0., READ, quiet)

    # The analytical sign is used only after the actual run.
    level = threshold(s, skew)
    require(abs(xi-level)>1.e-6, "avoid tangency in binary64 tests")
    on = xi > level
    require(len(sensor.fires) == int(on), "sensor comparator")
    require(len(packets) == 2*int(on), "packet count")
    if on:
        f, = sensor.fires
        require(1.033 < f < 1.041, "unexpected FIRE date")
        q, slope = free(f, xi, s-skew, s+skew)
        close(q, 1., "direct threshold check")
        require(slope>0, "wrong branch")
    close(sensor.b, .08, "sensor recovery")
    for z, z0 in zip(sensor.z, Z0):
        close(z-z0, 0. if on else .6, "sensor gain")
    for relay in relays:
        require(relay.mode=="READY" and not relay.fires, "relay activity")
        close(relay.b, .08, "relay recovery")
        for j, (z, z0) in enumerate(zip(relay.z, Z0)):
            close(z-z0, .6 if on and j==1 else 0., "relay gain")
        excess = 1.2*h(1.)*exp(-K*(READ-f-LINK-1.)) if on else 0.
        close(relay.q-REST, excess, "relay residual")
        require(REST <= relay.q < REST+6.310e-9, "residual bound")
    return int(on)


def main():
    require(W_MAX<500 and FREE<READ-2.041, "energy or separation")
    q1 = free(1., 1, LO, LO)[0]
    q2 = free(1.033, 1, LO, LO)[0]
    require(free(1.033, 1, LO, LO)[1] > .0047, "rising before crossing")
    d1 = free(1., 1, LO, LO)[1]
    d2 = free(1.041, -1, HI, HI)[1]
    require(q1 < .999489 and q2 < .999997 and d1 > .0262 and d2 < -.00023,
            "peak bracket")
    print(f"Side arrivals in [{LO},{HI}], |xi| <= 1, epsilon={EPS:g}.")
    print(f"Rounded maxima for q(1) and free q(1.033): {q1:.10f}, {q2:.10f}.")
    print(f"Rounded slope extrema at 1+ and 1.041: {d1:.9f}, {d2:.9f}.")
    print(f"y*={Y:.12f}, critical centre gap={gap(.5):.15f}.")
    n = 120
    settings = [(s,0.) for s in (LO,gap(1.),gap(.75),gap(2/3),.59744,
                                  gap(.5),gap(1/3),gap(.25),gap(0.),HI)]
    settings += [(.597445,u) for u in (-.000025,.000025)]
    print("Gap, half-skew, analytic FIRE probability, deterministic midpoint hits out of 120")
    total = hits = 0
    for s, u in settings:
        count = sum(trial((2*j+1)/n-1., s, u) for j in range(n))
        p = probability(s,u)
        require(abs(count-n*p) <= .5000001, "uniform midpoint discrepancy")
        print(f"{s:.15f} {u:+.6f} {p:.9f} {count:3d}")
        total += n
        hits += count
    for x, u in product((-.999,-.25,0.,.25,.999), (0.,-1.e-6,1.e-6)):
        s = gap((1-x)/2,u)
        require(abs(threshold(s,u)-x)<1.e-9, "inverse gap")
        for offset in (-1.e-4,1.e-4):
            hits += trial(x+offset,s,u)
            total += 1
    print(f"{total} trials, {hits} sensor FIREs, {2*hits} silent central writes.")
    print("All checks passed. Exact tangencies excluded from floating-point tests.")


if __name__ == "__main__":
    main()
