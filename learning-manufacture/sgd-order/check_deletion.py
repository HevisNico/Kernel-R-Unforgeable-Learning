"""Check the same-data, single-removal construction for the sharp bounds."""

import numpy as np

from check_many import jacobian, limit_root, start
from network import forward, step


def instance(epochs, fillers):
    # ID 0 is withdrawn. Pair j occupies the original final group of epoch j.
    u = [0]
    for j in range(1, epochs+1):
        u.extend((3*j+1, 3*j-1))
    u.extend(3*epochs+3+k/(fillers+1) for k in range(1, fillers+1))
    u = np.asarray(u)
    v = u/(3*epochs+4)
    x = np.column_stack((np.ones(len(u)), v, v*v))
    assert len(np.unique(u)) == len(u)
    width = len(x)-2
    schedules = []
    for sign in (1, -1):
        schedule = []
        for j in range(epochs):
            pair = [2*j+1, 2*j+2]
            before = [i for i in range(len(x)) if i not in pair]
            seq = before + pair[::-sign]
            assert len(before) == width and before[0] == 0
            assert sorted(seq) == list(range(len(x)))
            schedule.append(seq)
        schedules.append(np.asarray(schedule))
    return x, schedules


def replay(x, schedule, rates, net, deleted):
    b = len(x)-2
    for epoch, eta in zip(schedule, rates, strict=True):
        kept = epoch[epoch != 0] if deleted else epoch
        for offset in range(0, len(kept), b):
            ids = np.sort(kept[offset:offset+b])
            target = np.tile([1., 0.], (len(ids), 1))
            net = step(net, x[ids], target, eta)
    logits = forward(net, np.zeros((1, 3)))[1][0]
    return logits[0]-logits[1]


def check(epochs, fillers, scale, shared):
    x, (pos, neg) = instance(epochs, fillers)
    n = epochs if shared else 2*epochs
    rates = np.full(n, limit_root())
    nets = [start(i % epochs + 1, 1 if i < epochs else -1, scale)
            for i in range(2*epochs)]
    # Compensate for normalization of inputs to [0,1] in this fixture.
    k = 3*epochs + 4
    for net in nets:
        net[0][0][:] *= np.array([[1.], [k], [k*k]])
        assert (replay(x, pos, rates[:epochs], net, False) ==
                replay(x, neg, rates[:epochs], net, False))

    def residual(theta):
        return np.array([replay(x, pos, theta[:epochs], net, True)
                         - replay(x, neg, theta[-epochs:], net, True)
                         for net in nets[:n]])

    for _ in range(4):
        rates -= np.linalg.solve(jacobian(residual, rates), residual(rates))
    largest = np.max(np.abs(residual(rates)))
    minimum = np.linalg.svd(jacobian(residual, rates), compute_uv=False)[-1]
    print(epochs, "shared" if shared else "separate", "width", len(x)-2,
          "rate range", f"{min(rates):.5f}", f"{max(rates):.5f}",
          "min singular value", f"{minimum:.4f}",
          "gap residual < 1e-10", bool(largest < 1e-10), flush=True)
    assert np.all((rates > 1.8) & (rates < 2.))
    assert largest < 1e-10 and minimum > 0.4


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for steps in (1, 2, 4):
        for same in (True, False):
            check(steps, 2048, 10., same)
