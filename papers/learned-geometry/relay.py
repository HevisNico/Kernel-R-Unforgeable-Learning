"""A reusable timing gate on a fixed cube of nominal R modules.

Run with Python 3 and the adjacent sim.py. Only the standard library is used.
Each matching edge has one sensor. Only its initial charge varies. Its FIRE
writes both gates. All clocks start from the same launch and run locally.
The sign mask sets initial charges, never runtime routing. There is no state
reset or subsequent drive in the unperturbed trials.

Probe runs advance or delay a single site's outgoing weak pairs for one frame.
A late probe is a causal intervention on that transmission. The unperturbed
run never intervenes. The tested observable is the time of a merger FIRE.
The full state of a blocked gate may still depend on its incoming pulses.
"""
from heapq import heappop, heappush
from itertools import count
from math import exp

from sensor import EPS, gap
from sim import A, K, Cell, FREE, REST, TRIPLE, W_MAX, Z0, h, require, root

T = 20.
FIRST = 25.
TAU = root(lambda t: 1.8 * h(t) - .9, 1.)
STRONG, WEAK = (1,), (0, 2)
V = tuple(range(8))
# The merger's physical port order is fixed in every experiment.
NBR = {v: (v ^ 1, v ^ 2, v ^ 4) for v in V}
ARCS = tuple((u, v) for v in V for u in NBR[v])
EDGES = frozenset((u, v) for u, v in ARCS if u < v)

RING = (0, 1, 3, 2, 6, 7, 5, 4)
CHORDS = EDGES - frozenset(tuple(sorted((u, v)))
                             for u, v in zip(RING, RING[1:] + RING[:1]))


def blocked(mask, u, v):
    return (min(u, v), max(u, v)) in mask


def near(x, y, msg, eps=2e-9):
    require(abs(x - y) < eps, f"{msg}: {x} vs {y}")


def run(mask, frames, probe=None):
    """Continuous local flows between deliveries, with a causal event queue.

    A wake event one time unit after each arrival advances a cell through the
    raw pulse's expiry. Any subsequent isolated evolution cannot fire. The
    shortest contact delay is one, so even a FIRE discovered at a wake cannot
    deliver a pulse before the current event time.
    """
    require(mask <= CHORDS and frames > 0, "bad run arguments")
    stop = FIRST + T * (frames - 1) + 18.
    names = ([("clock", v) for v in V] + [("m", v) for v in V] +
             [("sensor", u, v) for u, v in sorted(CHORDS)] +
             [(role, u, v) for role in ("g", "c") for u, v in ARCS])
    cells = {key: Cell(key) for key in names}
    for u,v in CHORDS:
        cells["sensor",u,v].q = REST + (.71 if (u,v) in mask else -.63)*EPS
    last = dict.fromkeys(names, 0.)
    queue, serial = [], count()
    now = 0.

    def schedule(t, key, ports, sender):
        require(t >= now - 1.e-10, "delivery scheduled in the past")
        heappush(queue, (t, next(serial), key, ports, sender))

    def pairs(t, u, k, sender):
        # The probe changes only a message's time. It does not write a cell.
        if probe is not None and (u, k) == probe[:2]:
            t += probe[2]
        for v in NBR[u]:
            schedule(t, ("g", u, v), WEAK, sender)

    def send(key, t):
        if key[0] == "sensor":
            _, u, v = key
            schedule(t + 1., ("g", u, v), STRONG, key)
            schedule(t + 1., ("g", v, u), STRONG, key)
        elif key[0] == "clock":
            v = key[1]
            schedule(t + T - TAU, key, TRIPLE, key)
            for u in NBR[v]:
                schedule(t + 1., ("g", u, v), STRONG, key)
                schedule(t + 3., ("c", u, v), (0, 1), key)
        elif key[0] == "g":
            _, u, v = key
            schedule(t + 1.30, ("c", u, v), (2,), key)
        elif key[0] == "c":
            _, u, v = key
            schedule(t + 1., ("m", v), (NBR[v].index(u),), key)
        else:
            pairs(t + 16.17, key[1], len(cells[key].fires), key)

    for v in V:
        schedule(FIRST - 1. - TAU, ("clock",v), TRIPLE, "launch")
        pairs(FIRST + .52, v, 0, "launch")
    for u,v in sorted(CHORDS):
        schedule(0., ("sensor",u,v), STRONG, "launch")
        schedule(gap(.5), ("sensor",u,v), WEAK, "launch")

    while queue and queue[0][0] <= stop:
        now, _, key, ports, sender = heappop(queue)
        cell = cells[key]
        cell.advance(last[key], now, send)
        last[key] = now
        if ports:
            cell.receive(now, ports, sender)
            schedule(now + 1., key, (), "wake")

    def unexpected(*_):
        raise AssertionError("FIRE after the last raw pulse")

    for key, cell in cells.items():
        cell.advance(last[key], stop, unexpected)
        if key[0] == "sensor":
            require(len(cell.fires) == int(key[1:] in mask), "incorrect sensor")
            if cell.fires:
                require(1.033 < cell.fires[0] < 1.041, "sensor emission")
            continue
        require(len(cell.fires) == frames, f"FIRE count at {key}")
        require(cell.min_gap >= FREE - 1.e-9, f"port overlap at {key}")
        require(cell.mode == "READY", f"end mode at {key}")
        near(cell.q, REST, "end charge")
        hot = key[0] == "g" and blocked(mask, key[1], key[2])
        for j, z in enumerate(cell.z):
            near(z, Z0[j] + (.6 if hot and j == 1 else 0.), "log gain")
        near(cell.b, min(1.1, .08 + .2 * frames) if hot else .08, "recovery")
    return cells


def hp(t):
    require(0. < t < 1., f"bad live age {t}")
    return A / (A - K) * (A * exp(-A * t) - K * exp(-K * t))


def slopes(t, arrivals):
    """Implicit derivatives of a rested three-port FIRE."""
    gains = (.3, 1.2, .3)
    ages = [t - a for a in arrivals]
    require(min(ages) > .04 and max(ages) < 1., "bad MARK or expiry")
    near(sum(g * h(s) for g, s in zip(gains, ages)), .9, "threshold")
    weights = [g * hp(s) for g, s in zip(gains, ages)]
    return [w / sum(weights) for w in weights]


def jacobians(cells, mask, frames, probe=None):
    """Read the recorded FIRE times after the run. Never drive the simulator."""
    matrices = []
    for k in range(frames):
        t = FIRST + T * k
        for v in V: near(cells["clock",v].fires[k], t - 1., "clock drift")
        mat = [[0.] * len(V) for _ in V]
        for v in V:
            m = cells["m", v].fires[k] - t
            require(4.302 < m < 4.405, "merger phase")
            signal = [cells["c", u, v].fires[k] - t + 1. for u in NBR[v]]
            merger = slopes(m, signal)
            for j, u in enumerate(NBR[v]):
                x = .52 if k == 0 else cells["m", u].fires[k-1] + 16.17 - t
                if probe is not None and (u, k) == probe[:2]:
                    x += probe[2]
                require(.46 <= x <= .59, "gate signal phase")
                g = cells["g", u, v].fires[k] - t
                if blocked(mask, u, v):
                    require(.450 < g < .452 < x, "hot phase")
                    # Even the small residual left by training is retained.
                    f = cells["sensor",min(u,v),max(u,v)].fires[0]
                    tail = 1.2 * h(1.) * exp(-K * (t + g - f - 2.)) if k == 0 else 0.
                    near(1.2 * exp(.6) * h(g) + tail, .9, "hot threshold")
                    gate = 0.
                else:
                    require(.897 < g < .996, "cold phase")
                    w = slopes(g, (x, 0., x))
                    gate = w[0] + w[2]
                y = signal[j] - 3.
                require(.636 < y < .738, "conditioner phase")
                cond = slopes(y, (0., 0., g - .70))[2]
                require(0. < cond < .368, "conditioning derivative")
                mat[v][u] = merger[j] * cond * gate
                require(mat[v][u] > .0025 if gate else mat[v][u] == 0., "local separation")
            require(sum(mat[v]) < .368, "row contraction")
        matrices.append(mat)
    return matrices


def audit_walks(matrices, mask):
    """Compare every entry of each Jacobian product to Boolean reachability."""
    tested = 0
    for start in range(len(matrices)):
        paths = {v: {v} for v in V}
        prod = [[float(v == u) for u in V] for v in V]
        for mat in matrices[start:]:
            prod = [[sum(mat[v][w] * prod[w][u] for w in V) for u in V] for v in V]
            paths = {v: {u for w in NBR[v] if not blocked(mask, v, w)
                         for u in paths[w]} for v in V}
            for v in V:
                for u in V:
                    require((prod[v][u] > 0.) == (u in paths[v]), "support")
                    tested += 1
    return tested


def perturb(mask, frames, mats, start):
    """Independently check derivative columns by paired physical interventions."""
    delta = .0002
    largest, tested = 0., 0
    for u in V:
        trials = []
        for sign in (-1, 1):
            probe = (u, start, sign * delta)
            cells = run(mask, frames, probe)
            jacobians(cells, mask, frames, probe)
            trials.append(cells)
        col = [float(v == u) for v in V]
        for k in range(start, min(start + 4, frames)):
            col = [sum(mats[k][v][w] * col[w] for w in V) for v in V]
            for v in V:
                low, high = (c["m", v].fires[k] for c in trials)
                fd = (high - low) / (2 * delta)
                largest = max(largest, abs(fd - col[v]))
                require(abs(fd - col[v]) < 2.e-7, "finite difference")
                if col[v] == 0.:
                    near(high, low, "blocked effect", 1.e-10)
                else:
                    require(high > low, "missed physical influence")
                tested += 1
    return tested, largest


def main():
    require(W_MAX < 500., "energy")
    frames = 12
    print("Fixed 8-site cube, 68 cells, 12 frames, no resets")
    for label, mask in (("all open", frozenset()), ("half open", frozenset(sorted(CHORDS)[:2])),
                        ("one octagon", CHORDS)):
        cells = run(mask, frames)
        mats = jacobians(cells, mask, frames)
        tested = audit_walks(mats, mask)
        norm = max(sum(row) for mat in mats for row in mat)
        print(f"{label}: {sum(len(c.fires) for c in cells.values())} FIREs, "
              f"{2*len(mask)} hot gates, max row sum {norm:.6f}, "
              f"{tested} support checks")
        if mask:
            for start in (0, 8):
                total, err = perturb(mask, frames, mats, start)
                print(f"  input frame {start}: {total} differences, "
                      f"max derivative error {err:.2e}")
    print("All checks passed.")


if __name__ == "__main__":
    main()
