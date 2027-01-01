"""One nominal Kernel R cell, five external pulses. Python 3.10+, no packages.

See HevisNico/kernel-R, model/CELL.md at 0872fded225d4495560c4e847ccb59c2fa7e1929.
The physical port order is A,C,B. The two outer ports A,B are matched.
run(x,y) takes two bits. Its .first is the initial direction read at age
0.01, .relation is the central FIRE bit, and .state is the cell at t=20,
before any probe. Everything outside .state is diagnostic data. In particular
the cell does not retain the input, the early reading, or the work trace.
No stochastic source, external reset, or private access control is simulated.
"""
from dataclasses import dataclass
from itertools import product
from math import exp, expm1, fsum, log


A, K, REST, AUX = log(4), 0.5, 0.1, 0.025
B, PUMP, GAP, CUT = 0.08, 10.0, 1.5, 20.0
LM, LS, LE = log(1.25)/0.02, log(8)/1.06, A/0.15


def h(u):
    return A/(A-K) * (exp(-K*u) - exp(-A*u))


M = (1-AUX)/h(0.02)
WORK_BOUND = (3*4 + 3*M + 1)*A + 1.1 + 4.5*LM + 2.4*LE


def excess(s, g, u):
    """Uninterrupted READY excess through age u in [0,1]."""
    return s*exp(-K*u) + g*h(u)


def peak(s, g):
    """Peak age and absolute charge if no FIRE interrupted the pulse."""
    w = g*A/(A-K)
    u = min(1.0, max(0.0, log(A*w/(K*(s+w)))/(A-K)))
    return u, REST + excess(s, g, u)


def crossing(s, g):
    hi, maximum = peak(s, g)
    if maximum < 1:
        return None
    lo = 0.0
    for _ in range(60):
        mid = (lo + hi)/2
        if REST + excess(s, g, mid) < 1:
            lo = mid
        else:
            hi = mid
    return hi


@dataclass(frozen=True)
class Term:
    """Contribution amplitude * exp(-rate * (t-start)) on [start, stop)."""
    start: float
    stop: float
    amplitude: float
    rate: float

    def deficit(self, t):
        """Integral against exp(-10*(t-u)), without subtracting from 100."""
        end = min(t, self.stop)
        if end <= self.start:
            return 0.0
        length = end - self.start
        gap = abs(PUMP-self.rate)
        factor = -expm1(-gap*length)/gap if gap else length
        return self.amplitude * exp(-PUMP*(t-end) - min(PUMP, self.rate)*length) * factor


def work_terms(t, g, fire_age):
    """At most one active auxiliary. MARK precedes any FIRE in this run."""
    yield Term(t, t+0.02, M*A, A)                      # READY sensor
    yield Term(t+0.02, t+0.04, LM, LM)                # MARK
    yield Term(t+0.04, t+1.10, 0.8*LS, LS)            # SILENT
    yield Term(t+1.10, t+1.25, 0.1*LE, LE)            # ERROR
    if fire_age is None:
        yield Term(t, t+1, g*A, A)
        yield Term(t+1.10, t+1.25, 8*0.1*LE, LE)      # gain movement
    else:
        fire = t + fire_age
        yield Term(t, fire, g*A, A)
        yield Term(fire, fire+1, A, A)                # FAST
        yield Term(fire+1, fire+1+log(2.5)/B, 1.1, 0) # SLOW


@dataclass(frozen=True)
class State:
    """No active currents. All modes READY. E is represented by 100-E."""
    q: float
    gains: tuple[float, float, float]  # A,C,B, the exponentials of z
    reserve_deficit: float
    sensors: tuple = (AUX, AUX, AUX)
    recovery: float = B

    def probe_peak(self):
        """Counterfactual central pulse at t=20. A real probe can write."""
        return peak(self.q-REST, self.gains[1])[1]


@dataclass(frozen=True)
class Run:
    first: int
    relation: int
    state: State
    q_before: float
    ready_peak: float
    fire: float | None
    work: tuple[Term, ...]


def read_direction(s, g, port):
    """Positive main slope excludes FAST and SLOW. Sample at age 0.01."""
    u = 0.01
    q = REST + excess(s, g, u)
    j = g*A*exp(-A*u)
    dq = j - K*(q-REST)
    m = [AUX, AUX]
    dm = [0.0, 0.0]
    m[port] += M*h(u)
    dm[port] = M*A*exp(-A*u) - K*(m[port]-AUX)
    for i in range(2):
        d = (dm[i] + K*(m[i]-AUX))/M
        if q < 0.12 and dq > 0 and d > 0 and j < 0.4*d:
            return i
    return None


def run(x, y):
    if any(type(bit) is not int or bit not in (0, 1) for bit in (x, y)):
        raise ValueError("use two bits, 0 for A and 1 for B")
    # E(0)=100. The inward bound excludes an energy-gate transition.
    assert WORK_BOUND < 241 < PUMP*50 and GAP > 1.25
    s = 0.0
    doses = [0, 0]
    terms, readings = [], []
    for j, port in enumerate((x, y, 1-x, 1-y)):
        g = 0.3*exp(0.6*doses[port])
        assert peak(s, g)[1] < 0.612
        # At later outer pulses q stays above the read gate up to MARK.
        if j:
            assert REST + s*exp(-K*0.02) > 0.12
        readings.append(read_direction(s, g, port))
        terms.extend(work_terms(j*GAP, g, None))
        s = excess(s, g, 1)*exp(-K*(GAP-1))
        doses[port] += 1
    outer = tuple(0.3*exp(0.6*d) for d in doses)
    assert readings == [x, None, None, None]
    # Under every later READY input, J=sum(g_i p_i) >= g_i D_i.
    # D_i is the compensated auxiliary drive divided by M. It is
    # nonpositive in the draining modes. Gains cannot decrease.
    assert doses == [2, 2] and 0.4 < min(outer) <= max(outer) < 4
    central = 1.2
    t = 4*GAP
    maximum = peak(s, central)[1]
    age = crossing(s, central)
    terms.extend(work_terms(t, central, age))
    if age is None:
        fire = None
        q = REST + excess(s, central, 1)*exp(-K*(CUT-t-1))
        central *= exp(0.6)
    else:
        assert 0.78 < age < 0.79
        fire = t + age
        reopen = fire + 1 + log(2.5)/B
        assert t+0.04 < fire < t+1.10 < t+1.25 < reopen < CUT
        q = REST
    deficit = fsum(term.deficit(CUT) for term in terms)
    state = State(q, (outer[0], central, outer[1]), deficit)
    return Run(readings[0], int(fire is not None), state,
               REST+s, maximum, fire, tuple(terms))


def check():
    print("history  first  q(6)        READY peak  FIRE  q(20)       100-E(20)    central probe")
    for x, y in product(range(2), repeat=2):
        r = run(x, y)
        twin = run(1-x, 1-y)
        # Port exchange is a symmetry of the nominal law. Compare every
        # term's timing, amplitude and rate, not rounded terminal reserves.
        assert r.work == twin.work and r.state == twin.state
        assert r.first != twin.first and r.relation == x ^ y
        assert (r.state.probe_peak() >= 1) == (x == y)
        assert 0 < r.state.reserve_deficit < 1
        name = "".join("AB"[p] for p in (x, y, 1-x, 1-y)) + "C"
        print(f"{name}    {'AB'[r.first]}      {r.q_before:.8f}  {r.ready_peak:.8f}  "
              f"{r.relation}     {r.state.q:.8f}  {r.state.reserve_deficit:.5e}  "
              f"{'FIRE' if r.state.probe_peak() >= 1 else 'silent'}")
    print(f"Work bound {WORK_BOUND:.6f}. Two identical pairs of full work profiles.")
    print(f"Outer gains 0.300000 to {0.3*exp(1.2):.6f}. The joint first-read gate cannot recur.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check()
