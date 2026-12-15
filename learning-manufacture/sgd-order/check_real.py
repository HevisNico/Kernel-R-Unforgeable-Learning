"""Numerical checks of the positive-coefficient theorem. No data downloads.

The shifted-line checks are on a scalar recurrence. The optimizer checks
train a full network on a separate public, synthetic fixture.
"""

from itertools import product
from math import atanh
from mpmath import mp
import numpy as np

from network import forward, initialize, predict, softmax, step

mp.dps = 68


def shifted(rows, offsets, x):
    # g(x) = sigmoid(x + i*pi) for real nonzero x.
    z = [x]
    for row, b in zip(rows, offsets, strict=True):
        z.append(x+b-sum(w/(-mp.expm1(-u)) for w, u in zip(row, z, strict=True)))
    return z


def check_branches():
    rows = [[mp.sqrt(2+j+t)/10 for j in range(t)] for t in range(1, 6)]
    offsets = [sum(w*mp.mpf((j+2) % 3)/2 for j, w in enumerate(row)) for row in rows]
    branches = [(-mp.mpf(50), mp.mpf(50))]
    for t in range(len(rows)+1):
        next_branches, signs = [], []
        for lo, hi in branches:
            a, b = lo, hi
            # The endpoints of child branches are excluded. Only use midpoints.
            for _ in range(170):
                m = (a+b)/2
                val = shifted(rows[:t], offsets[:t], m)[-1]
                if val == 0:
                    break
                if val > 0:
                    b = m
                else:
                    a = m
            zs = shifted(rows[:t], offsets[:t], m)
            assert abs(zs[-1]) < mp.mpf("1e-36")
            signs.append(tuple(int(u > 0) for u in zs[:-1]))
            next_branches.extend(((lo, m), (m, hi)))
        assert signs == list(product((0, 1), repeat=t))
        print("Row", t, "zeros and distinct sign words:", len(signs))
        branches = next_branches


def check_arrays():
    # Compare velocity updates with their cumulative triangular arrays.
    rng = np.random.default_rng(128)
    x = rng.normal(size=(8, 3))
    y = np.eye(3)[[1, 2, 1, 1, 0, 2, 0, 0]]
    net = initialize(rng, (3, 5, 2, 3))
    rates = np.array([np.sqrt(2)/10, np.pi/20, 0.1, 0.2])
    beta = np.array([0.0, 0.7, 0.5, 0.8])
    batches = ([0, 2, 4], [3, 3, 2], [6], [1, 7, 5, 2])

    def add(a, b, scale):
        return [tuple(x0+scale*y0 for x0, y0 in zip(g, h, strict=True))
                for g, h in zip(a, b, strict=True)]

    def descent(a, j):
        ids = batches[j]
        return add(step(a, x[ids], y[ids], 1.), a, -1)

    for lookahead in (False, True):
        # Direct algorithm.
        p, velocity = net, add(net, net, -1)
        direct = []
        for j, rate in enumerate(rates):
            query = add(p, velocity, beta[j]) if lookahead else p
            direct.append(query)
            move = descent(query, j)
            velocity = add(add(net, net, -1), velocity, beta[j])
            velocity = add(velocity, move, rate)
            p = add(p, velocity, 1)
        direct.append(p)

        # Independently unroll the triangular coefficient formula.
        responses = []
        for t in range(len(rates)+1):
            query = net
            for j in range(t):
                factor = sum(np.prod(beta[j+1:k]) for k in range(j+1, t+1))
                if lookahead and t < len(rates):
                    factor += np.prod(beta[j+1:t+1])
                assert factor > 0
                query = add(query, responses[j], rates[j]*factor)
            for pair1, pair2 in zip(direct[t], query, strict=True):
                for left, right in zip(pair1, pair2, strict=True):
                    np.testing.assert_allclose(left, right, rtol=0, atol=1e-13)
            if t < len(rates):
                responses.append(descent(query, t))
        print("Lookahead" if lookahead else "Heavy ball", "all iterates within 1e-13")


def check_collision_fixture():
    # Independent evaluation of the formula used in check_thresholds.py.
    x = np.array([[1.], [-1.]])
    target = np.array([[1., 0.]])
    probe = np.array([[0.]])
    for reflect in (-1, 1):
        net = [(np.array([[reflect*atanh(0.5)]]), np.zeros(1)),
               (np.array([[1., 0.]]), np.zeros(2))]
        for i in range(2):
            h = reflect*(0.5-i)
            r = 1/(1+np.exp(h))
            for rate in (0.25, 1.8, 1.83, 2., 3.):
                out = step(net, x[i:i+1], target, rate)
                logits = forward(out, probe)[1][0]
                z = 2*rate*r+(1+2*rate*r*h)*np.tanh(0.75*rate*r)
                assert abs(logits[0]-logits[1]-z) < 1e-14
                assert abs(predict(out, probe)[0, 0]-1/(1+np.exp(-z))) < 1e-14
    print("Both reflected networks match the scalar formula at five rates")


def score(net, pars):
    """Three rows of general triangular updates, with three weighted records."""
    x = np.array([[-1., .3], [0., -1.], [1., .8]])
    y = np.eye(3)
    gradients = []
    current = net
    for j in range(3):
        mu = list(pars[6+2*j:8+2*j])
        mu.append(1-sum(mu))
        a, z = forward(current, x)
        delta = np.array(mu)[:, None]*(softmax(z)-y)
        second = (a[1].T @ delta, delta.sum(axis=0))
        first_delta = (delta @ current[1][0].T)*(1-a[1]**2)
        first = (x.T @ first_delta, first_delta.sum(axis=0))
        gradients.append([first, second])
        current = net
        for k, grad in enumerate(gradients):
            weight = pars[j*(j+1)//2+k]
            current = [(w-weight*dw, b-weight*db)
                       for (w, b), (dw, db) in zip(current, grad, strict=True)]
    return predict(current, np.array([[.4, .1]]))[0, 0]


def check_rank():
    rng = np.random.default_rng(349)
    nets = [initialize(rng, (2, 4, 3)) for _ in range(25)]
    p = np.array([.8, .2, 1.1, 1., .7, .9, .1, .2, .45, .15, .12, .5])

    def obs(q):
        return np.array([score(net, q) for net in nets])

    jac = np.stack([obs(p+1e-22j*v).imag/1e-22 for v in np.eye(12)], axis=1)
    sv = np.linalg.svd(jac, compute_uv=False)
    assert sv[-1] > 0.005
    direction = rng.normal(size=12)
    fd = (obs(p+1e-6*direction)-obs(p-1e-6*direction))/(2e-6)
    assert np.max(np.abs(fd - jac @ direction)) < 1e-8
    print("25 starts and 12 coordinates: smallest singular value > 0.005")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_branches()
    check_arrays()
    check_collision_fixture()
    check_rank()
