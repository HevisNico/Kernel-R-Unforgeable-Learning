"""Numerical checks of the dimension-three lower-bound family in sharpness.md.

The proof uses perturbation of a nonsingular zero as the scale tends to
infinity. This script checks finite examples by ordinary network training.
"""

from math import atanh
import numpy as np

from network import forward, step


def inputs(length, sign):
    u = 3*np.arange(1, length+1)+sign
    return np.column_stack((np.ones(length), u, u*u))


def start(row, orientation, scale):
    center = 3*row
    signal = orientation*atanh(0.5)*np.array([-center, 1., 0.])
    gate = scale*np.array([center*center-2., -2.*center, 1.])
    return [(np.column_stack((signal, gate)), np.zeros(2)),
            (np.array([[1., 0.], [scale, 0.]]), np.array([scale, 0.]))]


def train_gap(x, rates, net):
    for point, rate in zip(x, rates, strict=True):
        net = step(net, point[None, :], np.array([[1., 0.]]), rate)
    logits = forward(net, np.zeros((1, 3)))[1][0]
    return logits[0]-logits[1]


def differences(theta, length, scale, shared):
    a, b = theta[:length], theta[-length:]
    x, y = inputs(length, 1), inputs(length, -1)
    output = []
    for orient in ((1,) if shared else (1, -1)):
        for row in range(1, length+1):
            net = start(row, orient, scale)
            output.append(train_gap(x, a, net)-train_gap(y, b, net))
    return np.asarray(output)


def scalar(t, sign):
    r = 1/(1+np.exp(sign/2))
    return 2*t*r + (1+sign*t*r)*np.tanh(0.75*t*r)


def limit_root():
    lo, hi = 1.8, 2.
    for _ in range(55):
        t = (lo+hi)/2
        if scalar(t, 1) < scalar(t, -1):
            lo = t
        else:
            hi = t
    return (lo+hi)/2


def jacobian(f, x):
    # Complex-step differentiation of simultaneous SGD, no finite differences.
    return np.stack([np.imag(f(x+1e-22j*v))/1e-22 for v in np.eye(len(x))], axis=1)


def check(length, shared):
    n = length if shared else 2*length
    rates = np.full(n, limit_root())
    errors = [np.max(np.abs(differences(rates, length, scale, shared)))
              for scale in (10., 14., 18.)]
    assert errors[0] > errors[1] > errors[2]
    assert errors[2] < 1e-8

    def residual(x):
        return differences(x, length, 10., shared)

    for _ in range(3):
        rates -= np.linalg.solve(jacobian(residual, rates), residual(rates))
    assert np.all((rates > 1.8) & (rates < 2.))
    assert np.max(np.abs(residual(rates))) < 1e-10
    smallest = np.linalg.svd(jacobian(residual, rates), compute_uv=False)[-1]
    assert smallest > 0.45
    print(length, "shared" if shared else "separate", n, "logit gaps < 1e-10,",
          "minimum singular value > 0.45")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for steps in (1, 2, 4, 8):
        for same in (True, False):
            check(steps, same)
