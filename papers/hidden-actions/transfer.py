#!/usr/bin/env python3
"""Numerical checks for the delay-transfer bounds and a learned pair.

Run with python3 transfer.py. Standard library only, no input files.
The numerical checks are not interval proofs. Learning uses reset slots,
one spike per cell, and a unit dose on each active port of a silent cell.
No recovery, energy or continuous learning dynamics are simulated.
"""

from itertools import product
from math import exp, fsum, log
from random import Random


A, KAPPA = log(4), 0.5
SCALE = A / (A - KAPPA)


def h(t):
    return SCALE * (exp(-KAPPA * t) - exp(-A * t))


def slope(t):
    return SCALE * (A * exp(-A * t) - KAPPA * exp(-KAPPA * t))


def curvature(t):
    return SCALE * (A**2 * exp(-A * t) - KAPPA**2 * exp(-KAPPA * t)) / slope(t)


def crossing(ports, threshold, lo, hi):
    """Solve sum g h(t - arrival) = threshold on the increasing branch."""
    slow = fsum(g * exp(KAPPA * t) for t, g in ports)
    fast = fsum(g * exp(A * t) for t, g in ports)

    def charge(t):
        return SCALE * (slow * exp(-KAPPA * t) - fast * exp(-A * t))

    assert all(0 <= lo - t <= hi - t <= 1 + 1e-14 for t, _ in ports)
    assert charge(lo) <= threshold + 1e-13 and charge(hi) >= threshold - 1e-13
    for _ in range(50):
        mid = (lo + hi) / 2
        if charge(mid) < threshold:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


# Two gain assignments on the same DAG, with identical nominal crossings.
# A node at nominal time 0 sees arrivals at -age in its own coordinates.
# Nominal layer spacing 1 makes all physical edge delays nonnegative.
N_INPUTS, WIDTH = 5, 3
RADIUS = 0.04


def paired_graphs(depth, rng):
    graphs = ([], [])
    for layer in range(depth):
        start = N_INPUTS + layer * WIDTH
        for j in range(WIDTH):
            # One mandatory predecessor gives exact depth. Other edges can
            # skip layers, share ancestors and reconverge.
            parents = list(range(N_INPUTS)) if not layer else [start - WIDTH + j]
            degree = 2 + int(4 * rng.random())
            while len(parents) < degree:
                i = int(start * rng.random())
                if i not in parents:
                    parents.append(i)
            ages = [0.10 + 0.80 * rng.random() for _ in parents]
            for graph in graphs:
                gains = [0.1 + 2 * rng.random() for _ in parents]
                scale = 0.9 / fsum(g * h(t) for g, t in zip(gains, ages))
                graph.append([(i, t, scale * g) for i, t, g in zip(parents, ages, gains)])
    return graphs


def reverse_mass(graph):
    mass = [0.0] * (N_INPUTS + len(graph))
    mass[-1] = 1.0
    for v in reversed(range(N_INPUTS, len(mass))):
        edges = graph[v - N_INPUTS]
        total = fsum(g * slope(age) for _, age, g in edges)
        for i, age, g in edges:
            mass[i] += mass[v] * g * slope(age) / total
    assert abs(fsum(mass[:N_INPUTS]) - 1) < 1e-12
    return mass


def propagate(graph, shifts):
    dates = list(shifts)
    for edges in graph:
        ports = [(dates[i] - age, g) for i, age, g in edges]
        dates.append(crossing(ports, 0.9, 0, RADIUS))
    return dates[-1]


def log_mean(law, shifts, rate):
    return log(fsum(p * exp(rate * x) for p, x in zip(law, shifts))) / rate


def check_derivatives(graph, mass, direction):
    """Compare the edge sums to terminal variance and numerical derivatives."""
    means = list(direction)
    variation = second = 0.0
    for v, edges in enumerate(graph, N_INPUTS):
        weights = [g * slope(age) for _, age, g in edges]
        total = fsum(weights)
        mean = fsum(w * means[i] for w, (i, _, _) in zip(weights, edges)) / total
        means.append(mean)
        for w, (i, age, _) in zip(weights, edges):
            term = mass[v] * w / total * (means[i] - mean)**2
            variation += term
            second += curvature(age) * term
    mean = fsum(p * x for p, x in zip(mass, direction))
    variance = fsum(p * (x - mean)**2 for p, x in zip(mass, direction))
    assert abs(mean - means[-1]) < 1e-12 and abs(variance - variation) < 1e-12

    # A common offset keeps both sides of the centered difference admissible.
    step = 0.0001
    plus, minus = [propagate(graph, [RADIUS / 2 + e * x for x in direction])
                   for e in (step, -step)]
    assert abs((plus - minus) / (2 * step) - mean) < 1e-7
    assert abs((plus + minus - RADIUS) / step**2 - second) < 1e-5


def check_graphs():
    rng = Random(314159)
    # -h''/h' increases on [0,1]. Include the full possible change of age.
    low, high = curvature(0.10 - RADIUS), curvature(0.90 + RADIUS)
    bound = high * RADIUS**2 / 8
    profiles = list(product((0.0, RADIUS), repeat=N_INPUTS))
    profiles += [tuple(RADIUS * rng.random() for _ in range(N_INPUTS)) for _ in range(8)]
    print(f"DAG pairs: {len(profiles)} profiles each, radius {RADIUS:g}, Hoeffding bound {bound:.8f}")
    print("depth   max(d - mean)   radius * TV   signed witness gap")
    for depth in (1, 8, 64, 256):
        graphs = paired_graphs(depth, rng)
        masses = [reverse_mass(graph) for graph in graphs]
        laws = [mass[:N_INPUTS] for mass in masses]
        diff = [u - v for u, v in zip(*laws)]
        target = RADIUS * fsum(abs(x) for x in diff) / 2
        witness = tuple(RADIUS if x > 0 else 0.0 for x in diff)
        for graph, mass in zip(graphs, masses):
            check_derivatives(graph, mass, [x / RADIUS for x in witness])
        worst = 0.0
        for shifts in profiles:
            dates = [propagate(graph, shifts) for graph in graphs]
            for d, law in zip(dates, laws):
                mean = fsum(p * x for p, x in zip(law, shifts))
                assert log_mean(law, shifts, low) - 1e-12 <= d
                assert d <= log_mean(law, shifts, high) + 1e-12
                assert -1e-12 <= d - mean <= bound + 1e-12
                worst = max(worst, d - mean)
            gap = dates[0] - dates[1]
            assert abs(gap) <= target + bound + 1e-12
            if shifts == witness:
                assert abs(gap - target) <= bound + 1e-12
                measured = gap
        print(f"{depth:5d}   {worst:13.8f}   {target:11.8f}   {measured:18.8f}")


# The same finite multiset in two orders. Repeated entries are distinct
# ports fed by one source. Fixed edge delays align each nominal replay.
def latency(n):
    return crossing([(0, n)], 0.45, 0, 1)


DIRECT = 2 * latency(1)
ALIGN = latency(2) - latency(4)
PORTS = {
    "X1": [("x", 0)], "X2": [("X1", 0)],
    "Y1": [("y", 0)], "Y2": [("Y1", 0)],
    "U": [("x", DIRECT), ("Y2", 0), ("r", 0), ("s", 0)],
    "V": [("y", DIRECT), ("X2", 0)] + [("r", ALIGN), ("s", ALIGN)] * 2,
    "R": [("U", 0), ("V", 0)],
}


def slot(gains, lesson, line=None, shift=0.0, train=False):
    times = {key: shift if key == line else 0.0 for key in lesson}
    for cell, edges in PORTS.items():
        active = [(i, times[key] + delay) for i, (key, delay) in enumerate(edges)
                  if key in times]
        if not active:
            continue
        ports = [(t, gains[cell][i]) for i, t in active if gains[cell][i]]
        threshold = 0.9 if cell == "R" else 0.45
        if sum(g for _, g in ports) * h(1) < threshold:
            assert train, "replay would write"
            for i, _ in active:
                gains[cell][i] += 1
        else:
            lo = max(t for t, _ in ports)
            hi = min(t for t, _ in ports) + 1
            times[cell] = crossing(ports, threshold, lo, hi)
    return times


def learn(order):
    gains = {key: [0] * len(edges) for key, edges in PORTS.items()}
    for lesson in order:
        slot(gains, lesson, train=True)
    assert all(g == 1 for key in gains if key != "R" for g in gains[key])
    return gains


def check_learning():
    left = learn(("x", "x", "xy", "xy", "y", "y", "rs"))
    right = learn(("y", "y", "xy", "xy", "x", "x", "rs"))
    assert left["R"] == [2, 1] and right["R"] == [1, 2]
    eps = 1e-5
    for lesson in ("x", "y", "xy", "rs"):
        base = [slot(g, lesson) for g in (left, right)]
        assert base[0].keys() == base[1].keys()
        assert all(abs(base[0][v] - base[1][v]) < 1e-12 for v in base[0])
        for line in lesson:
            gradients = []
            for gains in (left, right):
                plus, minus = [slot(gains, lesson, line, e) for e in (eps, -eps)]
                gradients.append({v: (plus[v] - minus[v]) / (2 * eps) for v in base[0]})
            assert all(abs(gradients[0][v] - gradients[1][v]) < 1e-8 for v in base[0])
            if lesson == "rs":
                assert abs(gradients[0]["R"] - 0.5) < 1e-8

    def gap(delta):
        return slot(left, "rs", "r", delta)["R"] - slot(right, "rs", "r", delta)["R"]

    expected = (curvature(latency(2)) - curvature(latency(4))) / 12
    step = 0.001
    observed = (gap(step) - 2 * gap(0) + gap(-step)) / step**2
    assert abs(observed - expected) < 1e-7
    assert gap(0.04) > 0
    print("Learned R gains (2,1) and (1,2), matching replay times and gradients")
    print(f"rs: gradient (0.5, 0.5), second derivative gap {expected:.8f}, measured {observed:.8f}")
    print(f"rs: output gap for r delayed by 0.04 = {gap(0.04):.10f}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so numerical assertions are enabled.")
    check_graphs()
    check_learning()
