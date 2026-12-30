"""Event integrator for the nominal R cell with separated per-port cycles.

Uses analytic flows and numerical crossing times. Different ports can overlap.
The reserve stays in [50,100] by the work bound in the draft, so only its
always-open gate is represented. Each experiment supplies its own routing.
See https://github.com/HevisNico/kernel-R/blob/ef6a0ffbb18151fb4721f8c9617892c2e405bb12/model/CELL.md
"""
from dataclasses import dataclass, field
from math import exp, expm1, log

A, K = log(4), 0.5
LM, LS, LE = log(1.25) / 0.02, log(8) / 1.06, log(4) / 0.15
BIRTH = (0.3, 1.2, 0.3)
Z0 = tuple(map(log, BIRTH))
REST, TOL = 0.1, 1.e-11
TRIPLE = (0, 1, 2)


def h(x):
    return A / (A - K) * (exp(-K * x) - exp(-A * x))


M = 0.975 / h(0.02)
# Upper bound on mechanical work from the cell model, valid at all modes.
W_MAX = (3 * 4 + 3 * M + 1) * A + 1.1 + 4.5 * LM + 2.4 * LE


def require(ok, msg):
    if not ok:
        raise AssertionError(msg)


def root(f, right):
    """First zero on an interval where f is increasing."""
    left = 0.
    require(f(left) <= TOL and f(right) >= -TOL, "unbracketed crossing")
    for _ in range(58):
        mid = (left + right) / 2
        if f(mid) >= 0:
            right = mid
        else:
            left = mid
    return (left + right) / 2


# Each fresh sensor reaches MARK at t=.02 and returns to exact rest after
# MARK, SILENT and ERROR. Nominal ERROR starts after the raw pulse expires.
MARK = root(lambda x: M * h(x) - 0.975, 1.)
SILENT = MARK + log(1.25) / LM
ERROR = SILENT + log(8) / LS
FREE = ERROR + log(4) / LE
BREAKS = (MARK, SILENT, 1., ERROR, FREE)


@dataclass
class Cell:
    name: str
    b_enabled: bool = True
    b: float = 0.08
    z: list = field(default_factory=lambda: list(Z0))
    q: float = REST
    mode: str = "READY"
    raw: list = field(default_factory=lambda: [None] * 3)
    fires: list = field(default_factory=list)
    events: list = field(default_factory=list)
    min_gap: float = float("inf")

    def snapshot(self, t, what):
        self.events.append((t, what, self.mode, self.q, self.b, tuple(self.z)))

    def receive(self, t, ports, sender):
        for i in ports:
            old = self.raw[i]
            if old is not None:
                self.min_gap = min(self.min_gap, t - old)
                require(t - old >= FREE - TOL,
                        f"unhandled overlapping sensor at {self.name} port {i}")
            self.raw[i] = t
        self.snapshot(t, f"receive {sender} on {ports}")

    def advance(self, t, stop, send):
        while stop - t > TOL:
            # Stop at each change in raw waveform or sensor phase.
            end = min([stop] + [r + s for r in self.raw if r is not None
                                for s in BREAKS if r + s > t + TOL])
            dt = end - t
            drive = mark_mass = 0.
            errors = []
            for i, arrival in enumerate(self.raw):
                if arrival is None:
                    continue
                age = t - arrival
                m = age + dt / 2
                if m < 1:
                    # Reopening in the middle of a pulse uses its true tail.
                    drive += exp(self.z[i] - A * age)
                if MARK <= m < SILENT and self.mode != "READY" and self.b_enabled:
                    mark_mass += 0.5 * exp(-LM * (age - MARK))
                if ERROR <= m < FREE and self.mode == "READY":
                    errors.append((i, 0.8 * exp(-LE * (age - ERROR))))

            # Exact integral of b over a protected segment, including a cap.
            cap = dt
            if self.b + mark_mass * (-expm1(-LM * dt)) > 1.1:
                cap = -log(1 - (1.1 - self.b) / mark_mass) / LM

            def slow_exposure(x):
                u = min(x, cap)
                return (self.b * u + mark_mass * (u + expm1(-LM * u) / LM)
                        + 1.1 * (x - u))

            event = None
            if self.mode == "READY":
                def charge(x):
                    return REST + (self.q - REST) * exp(-K * x) + drive * h(x)

                # A sum of live canonical pulses has a single exponential
                # amplitude. Find its interior maximum before bracketing FIRE.
                peak = 0.
                if drive > 0:
                    c = drive * A / (A - K)
                    peak = min(dt, max(0., log(A * c / (K * (self.q - REST + c))) / (A - K)))
                if charge(peak) >= 1:
                    dt = root(lambda x: charge(x) - 1, peak)
                    event = "FIRE"
                self.q = charge(dt)
            elif self.mode == "FAST":
                crossing = log(self.q / 0.25) / A
                if crossing <= dt:
                    dt, event = crossing, "SLOW"
                self.q *= exp(-A * dt)
            else:
                needed = log(self.q / REST)
                if slow_exposure(dt) >= needed:
                    dt = root(lambda x: slow_exposure(x) - needed, dt)
                    event = "REOPEN"
                self.q *= exp(-slow_exposure(dt))

            self.b = min(1.1, self.b + mark_mass * (-expm1(-LM * dt)))
            for i, mass in errors:
                self.z[i] = min(log(4), self.z[i] + mass * (-expm1(-LE * dt)))
            t += dt
            if mark_mass:
                self.snapshot(t, "MARK under protection")
            if errors:
                self.snapshot(t, "ERROR while ready")
            if event == "FIRE":
                self.q, self.mode = 1., "FAST"
                self.fires.append(t)
                send(self.name, t)
            elif event == "SLOW":
                self.q, self.mode = 0.25, "SLOW"
            elif event == "REOPEN":
                self.q, self.mode = REST, "READY"
            if event:
                self.snapshot(t, event)
