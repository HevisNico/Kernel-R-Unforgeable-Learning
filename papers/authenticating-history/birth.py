"""Numerical check of a staggered first read and a simultaneous control.

Python 3.10+, standard library. The source law assumes independent uniform
READY offsets in [-D,D]. This script uses deterministic points and quadrature.
It does not simulate the source or claim exact measurement on hardware.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import product
from math import exp, expm1, fsum, isclose, log


A, K, P = log(4), 0.5, 10.0
REST, AUX, D = 0.1, 0.025, 1e-5
READ, CUT, G = 0.01, 2.0, 0.3
LM, LS, LE = log(1.25)/0.02, log(8)/1.06, A/0.15


def h(t):
    return A/(A-K) * (exp(-K*t) - exp(-A*t))


def integral(rate, t):
    """Integral of exp((P-rate)*u) from 0 to t."""
    return expm1((P-rate)*t)/(P-rate) if rate != P else t


M = (1-AUX)/h(0.02)
# Work after a sensor hits one, weighted from that instant. Both ports
# reach ERROR with the main cell READY. Movement of log gain costs 8x ERROR.
DRAIN = (LM*integral(LM, 0.02)
         + exp(P*0.02)*0.8*LS*integral(LS, 1.06)
         + exp(P*1.08)*9*0.1*LE*integral(LE, 0.15))


@dataclass(frozen=True)
class Port:
    sensor: float
    delay: float = 0.0

    def charge(self, delta, t):
        return AUX + delta*exp(-K*t) + self.sensor*h(max(t-self.delay, 0.0))

    def read(self, charge):
        return (charge-AUX-self.sensor*h(max(READ-self.delay, 0.0)))*exp(K*READ)

    def hit(self, delta):
        """First upward crossing for the stated parameter box."""
        t = 0.02
        for _ in range(4):
            m = self.charge(delta, self.delay+t)
            slope = self.sensor*A*exp(-A*t) - K*(m-AUX)
            t -= (m-1)/slope
        assert READ < t < 0.021 and abs(self.charge(delta, self.delay+t)-1) < 1e-13
        return t

    def work(self, t):
        return exp(P*self.delay)*(self.sensor*A*integral(A, t) + exp(P*t)*DRAIN)

    def J(self, delta):
        return self.work(self.hit(delta))

    def derivative(self, delta):
        t = self.hit(delta)
        dt = -exp(-K*(self.delay+t))/(self.sensor*A*exp(-A*t)-K*(1-AUX))
        return dt*exp(P*self.delay)*(self.sensor*A*exp((P-A)*t) + P*exp(P*t)*DRAIN)

    def inverse(self, value):
        """Invert increasing work in crossing time, then the crossing equation."""
        lo, hi = self.hit(D), self.hit(-D)
        assert self.work(lo)-1e-9 <= value <= self.work(hi)+1e-9
        for _ in range(42):
            t = (lo+hi)/2
            if self.work(t) < value:
                lo = t
            else:
                hi = t
        t = (lo+hi)/2
        return (1-AUX-self.sensor*h(t))*exp(K*(self.delay+t))


def conditional_rank(a, b, x, y, steps):
    """P[J_A <= J_A(x) | J_A + J_B = s] by composite Simpson quadrature."""
    s = a.J(x) + b.J(y)
    left = a.inverse(min(a.J(-D), s-b.J(D)))
    right = a.inverse(max(a.J(D), s-b.J(-D)))
    assert left < x < right and steps >= 2 and steps % 2 == 0

    def density(u):
        v = b.inverse(s-a.J(u))
        return 1/abs(b.derivative(v))

    def mass(lo, hi):
        step = (hi-lo)/steps
        terms = ((4 if i % 2 else 2)*density(lo+i*step)
                 for i in range(1, steps))
        return step/3 * (density(lo)+density(hi)+fsum(terms))

    # J_A decreases, so the lower tail of J_A is the upper tail of delta_A.
    low, high = mass(x, right), mass(left, x)
    return low/(low+high)


def receivers(first, gap=0.05):
    if first not in (0, 1) or not 0.04 <= gap <= 0.08:
        raise ValueError("outside the signed race")
    return Port(0.997*M, gap*first), Port(1.003*M, gap*(1-first))


def contrast(readings, gap=0.05, steps=8):
    """Measure which port arrived first and the residual conditional rank."""
    ma, mb = readings
    if ma > 0.51 and mb < 0.026:
        first = 0
    elif mb > 0.51 and ma < 0.026:
        first = 1
    else:
        raise ValueError("uncertain first arrival")
    a, b = receivers(first, gap)
    x, y = a.read(ma), b.read(mb)
    if not (-D < x < D and -D < y < D):
        raise ValueError("out-of-band reading")
    rank = conditional_rank(a, b, x, y, steps)
    if abs(rank-0.5) <= 1e-7:
        raise ValueError("unresolved numerical median")
    return first ^ int(rank < 0.5), rank


def measure(first, x, y, gap=0.05):
    a, b = receivers(first, gap)
    return a.charge(x, READ), b.charge(y, READ)


def lattice():
    """Simultaneous control. Uniform off-diagonal ordered pairs."""
    grid = [D*(2*i/15-1) for i in range(16)]
    for scale_a, scale_b in ((1.0, 1.0), (0.997, 1.003)):
        a, b = Port(scale_a*M), Port(scale_b*M)
        totals = Counter()
        for x, y in product(grid, repeat=2):
            if x == y:
                continue
            s = a.J(x)+b.J(y)
            totals[s] += 1
            if scale_a == scale_b:
                assert a.J(y)+b.J(x) == s
                assert (a.charge(x, READ) > b.charge(y, READ)) == (x > y)
        if scale_a == scale_b:
            assert totals and set(totals.values()) == {2}
        else:
            assert len(totals) == 240
            values = sorted(totals)
            assert min(v-u for u, v in zip(values, values[1:])) > 1e-4
        print(f"16-level simultaneous control, M factors {scale_a}, {scale_b}: "
              f"{len(totals)} numerical sums for 240 ordered pairs.")


def check():
    lattice()
    nominal = Port(M)
    a, b = Port(0.997*M), Port(1.003*M)
    for port in (nominal, a, b):
        assert port.J(-D) > port.J(0) > port.J(D)
        for x in (-D/2, 0, D/2):
            step = D/10
            diff = (port.J(x+step)-port.J(x-step))/(2*step)
            assert diff < 0 and isclose(port.derivative(x), diff, rel_tol=1e-7)
            assert abs(port.inverse(port.J(x))-x) < 1e-13

    for x, y in ((-0.8*D, 0.3*D), (0.65*D, 0.1*D), (-0.2*D, -0.5*D)):
        r = conditional_rank(nominal, nominal, x, y, 16)
        rev = conditional_rank(nominal, nominal, y, x, 16)
        assert (r < 0.5) == (x > y) and abs(r+rev-1) < 1e-8
    print("Matched ports: rank below 1/2 selects the larger A offset.")

    # Mismatch can change the decision even when A has the larger offset.
    x, y = 0.5*D, 0.499*D
    assert conditional_rank(a, b, x, y, 128) > 0.501
    assert conditional_rank(nominal, nominal, x, y, 128) < 0.5

    # Same birth, opposite first input. Conversely, fix the complete schedule
    # and keep the weighted sum constant while changing the sign.
    for gap in (0.04, 0.05, 0.08):
        for first in (0, 1):
            a, b = receivers(first, gap)
            assert contrast(measure(first, 0.8*D, -0.8*D, gap), gap)[0] == 1-first
            total = a.J(0)+b.J(0)
            for x in (-0.3*D, 0.3*D):
                y = b.inverse(total-a.J(x))
                assert -D < y < D and abs(a.J(x)+b.J(y)-total) < 1e-9
                measurements = measure(first, x, y, gap)
                sign, rank = contrast(measurements, gap)
                assert sign == first ^ int(x > 0)
                if first == 0 and gap == 0.05:
                    q2 = REST+G*h(1)*(exp(-K)+exp(-K*(1-gap)))
                    e2 = exp(-20)*(G*A*integral(A, 1)*(1+exp(P*gap))+total)
                    ma, mb = measurements
                    print(f"AB gap .05: early ({ma:.9f}, {mb:.9f}), rank {rank:.6f}, "
                          f"sign {sign}, q(2) {q2:.9f}, 100-E(2) {e2:.9e}.")
                assert abs(conditional_rank(a, b, x, y, 128)-rank) < 1e-8
    print("Gaps .04, .05, .08: changing only the first direction can flip the sign.")
    print("For each fixed order and gap: opposite signs on one energy level.")
    a, b = Port(0.997*M), Port(1.003*M)
    # Compare two points on a single, interior mismatched energy fibre.
    s = a.J(0)+b.J(0)
    ranks, charges = [], []
    for x in (-D/2, D/2):
        y = b.inverse(s-a.J(x))
        assert -D < y < D and abs(a.J(x)+b.J(y)-s) < 1e-9
        ma, mb = a.charge(x, READ), b.charge(y, READ)
        assert abs(a.read(ma)-x) < 1e-14 and abs(b.read(mb)-y) < 1e-14
        charges.append((ma, mb))
        r = conditional_rank(a, b, x, y, 16)
        fine = conditional_rank(a, b, x, y, 128)
        assert abs(r-fine) < 1e-9
        ranks.append(fine)
        print(f"Mismatch: m(0.01)=({ma:.9f}, {mb:.9f}), rank={fine:.6f}, "
              f"bit={int(fine < 0.5)}")
    assert ranks[0] > 0.5 > ranks[1]
    assert all(abs(m-n) > 0.9*D for m, n in zip(*charges))
    # Both auxiliary cycles end before CUT. No FIRE, no gain saturation.
    assert REST+2*G*h(1) < 1 and G*exp(0.6) < 4
    q = REST+2*G*h(1)*exp(-K*(CUT-1))
    deficit = exp(-P*CUT)*(2*G*A*integral(A, 1)+s)
    print(f"Shared q(2)={q:.9f}, 100-E(2)={deficit:.9e}. "
          "Ranks agree within 1e-9 at 16 and 128 panels.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check()
