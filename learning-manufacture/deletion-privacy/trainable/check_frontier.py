"""Numerical cross-checks for the changing-contribution results.

The discrete allocation problems are normalized comparison problems.
Use certify_training.py for finite calibration of the Digits simulation.
"""

from math import log, pi, sqrt
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from frontier import block, coefficients


def first_feasible(ok, high):
    lo = 1.
    assert ok(high)
    for _ in range(52):
        mid = (lo+high)/2
        if ok(mid):
            high = mid
        else:
            lo = mid
    return high


def capacity(r, b, j):
    if b <= 1 or j <= 1:
        return 0.
    end = min(r, j-1)
    flat = min(end, max(0., j-b))
    return flat*(1-1/b)+end-flat-log((j-flat)/(j-end))


def discrete(beta, q, upper):
    """Charge the deviation budget before or after paying for a cutoff."""
    h = beta**2/q

    def feasible(j):
        a = j
        for _ in range(q):
            if upper:
                # Smallest c such that 1/c+h/(1-c) <= a.
                if a < (1+sqrt(h))**2:
                    return False
                d = a+1-h
                c = 2/(d+sqrt(max(0., d*d-4*a)))
            else:
                if a <= 1:
                    return False
                c = 1/a
            a -= h/(1-c)
        return a >= 0.

    return first_feasible(feasible, (1+beta)**2+1.)


def check_limit():
    rng = np.random.default_rng(42)
    for r, b, j in rng.uniform(.25, 8, size=(100, 3)):
        u = np.minimum(b, j-np.linspace(0, r, 10001))
        integral = np.trapezoid(1-1/np.maximum(u, 1), dx=r/10000)
        assert abs(capacity(r, b, j)-integral) < 3e-7
    print("beta lower_q1024 limit upper_q1024 constant_share")
    for beta in (.25, .5, 1., 2., 4.):
        fixed = (1+beta)**2
        opt = first_feasible(lambda j: j-1-log(j) >= beta**2, fixed)
        assert abs(capacity(opt-1, opt, opt)-beta**2) < 1e-12
        assert abs(discrete(beta, 1, True)-fixed) < 1e-12
        for q in (4, 16, 64, 256, 1024):
            lo = discrete(beta, q, False)
            hi = discrete(beta, q, True)
            assert lo < opt < hi < fixed
        assert hi-lo < .01*opt
        print(*(f"{v:.6f}" for v in (beta, lo, opt, hi, fixed)))


def check_windows():
    """Test all three local inequalities on full, non-block covariances."""
    rng = np.random.default_rng(450)
    q, m, p = 3, 10, 4
    t = m*q
    center = np.eye(m)-np.ones((m, m))/m
    left, sing, _ = np.linalg.svd(center @ np.triu(np.ones((m, m))) @ center)
    nu = sing[:p].sum()/m
    assert np.isclose(nu, sum(1/np.sin(pi*j/m) for j in (1, 2))/m)
    count = 0
    for h in (1, 2, 4):
        n = h*m
        rows = np.repeat(left[:, :p], h, axis=0)/sqrt(h)
        u = np.repeat(np.triu(np.ones((t, t))), h, axis=0)
        for rep in range(10):
            eta = .12+.02*rep
            a = rng.normal(size=(t*h, 2*t*h))
            a /= np.linalg.norm(a, axis=1, keepdims=True)
            cov = .75*(a @ a.T)+.25*np.eye(t*h)
            if not rep:
                cov = .6*np.kron(block(t, 0), np.ones((h, h)))+.4*np.eye(t*h)
            inv = np.linalg.inv(cov)
            white = np.linalg.solve(np.linalg.cholesky(cov), u)
            s = 0.
            for i in range(q):
                ix = slice(i*n, (i+1)*n)
                c = np.trace(rows.T @ cov[ix, ix] @ rows)/n
                price = nu**2/c
                cuts = range(i*m, (i+1)*m)
                after = max(white[h*(k+1):, k] @ white[h*(k+1):, k] for k in cuts)
                survivor = np.sum(white[ix, -1]**2)
                joint = np.sum(white[:, cuts]**2)/m
                earlier = eta**2*np.trace(inv[:i*n, :i*n])
                assert price+s <= joint+earlier+1e-10
                assert price <= after+survivor+1e-10
                s += eta**2*n*(1-p/n)**2/(1-c)
                count += 1
            assert s <= eta**2*np.trace(inv)+1e-10
    print("local_window_checks", count)


def check_stationary():
    for t in range(2, 65):
        coeff = coefficients(t)
        a = coeff @ coeff
        f = np.zeros((t, 2*t-1))
        for i in range(t):
            f[i, i:i+t] = coeff
        u = np.triu(np.ones((t, t)))
        assert np.allclose(f[:, :t] @ f[:, :t], u)
        cov = f @ f.T/a
        assert np.allclose(cov[:-1, :-1], cov[1:, 1:])
        assert np.allclose(np.diag(cov), 1.)
        assert np.max(np.diag(u.T @ np.linalg.solve(cov, u))) <= a*a+1e-10
        # Discounted construction for the simultaneous stationary bounds.
        z = 1-1/(t*log(t))
        size = t+int(20/(1-z))
        seq = coefficients(size)*z**np.arange(size)
        lag = np.array([seq[:size-i] @ seq[i:] for i in range(t)])
        corr = lag[np.abs(np.subtract.outer(np.arange(t), np.arange(t)))]/lag[0]
        top = f[:, :t]*z**np.triu(np.arange(t)[None, :]-np.arange(t)[:, None])
        preimage = np.linalg.solve(top, u)
        actual = np.diag(u.T @ np.linalg.solve(corr, u))
        assert np.all(actual <= lag[0]*np.sum(preimage**2, axis=0)+1e-10)
        for mat in (corr, .6*corr+.1+(.3/4)*np.eye(t)):
            precision = np.linalg.inv(mat)
            assert np.triu(precision, 1).max() < 1e-10
            assert precision.sum(axis=1).min() > -1e-10
            white = np.linalg.inv(np.linalg.cholesky(mat))
            assert np.tril(white, -1).max() < 1e-10
    print("stationary_covariances", 63)


def check_training_covariance():
    """Full whitening versus decomposition into means and contrasts."""
    t, h, eta, c = 32, 4, 1/8, .6
    lam = (1-c)/h
    g = (h-1)*eta**2/h
    k = block(t, 0)
    full = c*np.kron(k, np.ones((h, h)))+(1-c)*np.eye(t*h)
    avg = c*k+lam*np.eye(t)
    w = np.linalg.inv(np.linalg.cholesky(full))
    z = np.linalg.inv(np.linalg.cholesky(avg))
    rng = np.random.default_rng(360)
    count = 0
    for cut in range(1, t+1):
        col = z[:, :cut].sum(axis=1)
        joint = (1-g)*(col @ col)+cut*g/lam
        tail = col[cut:] @ col[cut:]
        for case in range(10):
            v = rng.normal(size=7)
            v /= np.linalg.norm(v)
            shifts = np.zeros((t, h, len(v)))
            shifts[:cut] = v
            if case:
                r = rng.normal(size=(cut, h-1, len(v)))
                update = v+eta*r/np.linalg.norm(r, axis=2, keepdims=True)
                shifts[:cut, 1:] = update/np.maximum(1., np.linalg.norm(
                    update, axis=2, keepdims=True))
            white = w @ shifts.reshape(t*h, -1)
            mean = shifts.mean(axis=1)
            contrast = shifts-mean[:, None, :]
            total = np.sum(white**2)
            after = np.sum(white[cut*h:]**2)
            assert np.isclose(total, np.sum((z @ mean)**2)+np.sum(contrast**2)/(1-c))
            assert np.isclose(after, np.sum((z[cut:] @ mean)**2))
            assert total <= joint+1e-10 and after <= tail+1e-10
            if not case:
                assert np.isclose(after, tail)
            count += 1
    print("vector_history_checks", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_limit()
    check_windows()
    check_stationary()
    check_training_covariance()
