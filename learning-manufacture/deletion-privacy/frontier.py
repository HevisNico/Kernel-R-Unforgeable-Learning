"""Covariances and analytic costs for fixed-horizon deletion chains.

Research calculations in exact-real Gaussian models, evaluated numerically.
There is no production privacy implementation here.
"""

import numpy as np


def coefficients(n):
    j = np.arange(1, n)
    return np.r_[1., np.cumprod((2*j-1)/(2*j))]


def block(n, common):
    """Unit diagonal. 'common' is the variance of a shared block offset."""
    if not 0 <= common < 1:
        raise ValueError("common variance must be in [0,1)")
    c = coefficients(n)
    i = np.arange(n)
    lag = i[None, :]-i[:, None]
    root = np.where(lag >= 0, c[lag], 0.)
    gram = root @ root.T / (c @ c)
    np.fill_diagonal(gram, 1.)
    return (1-common)*gram+common


def batched(t, cap, blocks=None):
    if not 1 < cap <= t:
        raise ValueError("expected 1 < cap <= horizon")
    if cap == t and blocks is None:
        return np.eye(t)
    if blocks is None:
        blocks = max(1, int(cap/(2*(1+np.log(t/cap)))))
    if not 1 <= blocks < cap:
        raise ValueError("expected 1 <= blocks < cap")
    out = np.zeros((t, t))
    for ix in np.array_split(np.arange(t), blocks):
        out[np.ix_(ix, ix)] = block(len(ix), blocks/cap)
    return out


def costs(cov):
    """Columns describe every possible last active release, including T."""
    t = len(cov)
    assert np.allclose(cov, cov.T) and np.allclose(np.diag(cov), 1.)
    root = np.linalg.cholesky(cov)
    u = np.triu(np.ones((t, t)))
    white = np.linalg.solve(root, u)
    assert np.allclose(np.triu(white), u*white[:, -1, None])
    after = np.linalg.norm(np.tril(white, -1), axis=0)**2
    joint = np.linalg.norm(white, axis=0)**2
    assert np.allclose(joint-after, np.cumsum(white[:, -1]**2))
    return float(joint[-1]), float(after.max()), float(joint.max())


def lower_bound(t, cap):
    """Bounds on B, including the first increment and all window lengths."""
    bound = (1-np.sqrt((cap-1)/(t-1)))**2
    for m in range(2, t+1):
        nuclear = np.sum(.5/np.sin(np.pi*np.arange(1, m)/m))/m
        bound = max(bound, nuclear**2/(1-1/cap)-cap/(t//m))
    return float(bound)


def upper_bound(t, cap):
    """Explicit block estimate, minimized over legal block counts."""
    if cap == t:
        return 0.
    h = np.cumsum(coefficients(t)**2)
    return min(h[(t-1)//q]**2/(1-q/cap) for q in range(1, int(np.ceil(cap))))


def check():
    # The Schur complement gives a second calculation of each tail cost.
    cases = 0
    for t in (2, 3, 5, 9, 17, 32):
        for cap in (1.01, 1.5, (t+1)/2, t-.01, t):
            for q in range(1, int(np.ceil(cap))):
                cov = batched(t, cap, q)
                r, b, joint = costs(cov)
                tails = []
                for i in range(1, t):
                    pre = cov[:i, :i]
                    bridge = np.linalg.solve(pre, cov[:i, i:])
                    v = bridge.sum(axis=0)
                    cond = cov[i:, i:]-cov[i:, :i] @ bridge
                    tails.append(v @ np.linalg.solve(cond, v))
                assert np.isclose(b, max(tails))
                assert r <= cap+1e-8 and joint <= r+b+1e-8
                assert lower_bound(t, cap) <= b+1e-8
                h = coefficients((t+q-1)//q)
                assert b <= (h @ h)**2/(1-q/cap)+1e-8
                cases += 1
        for u in (.001, .01, .1):
            cov = np.eye(t)+u*(np.eye(t, k=1)+np.eye(t, k=-1))
            r, b, joint = costs(cov)
            assert lower_bound(t, r) <= b+1e-8
            assert np.isclose(b/u**2, 1., atol=3*u)
        cov = np.eye(t)
        assert np.allclose(costs(cov), (t, 0, t))
    for m in range(2, 65):
        p = np.eye(m)-np.ones((m, m))/m
        u = np.triu(np.ones((m, m)))
        sing = np.linalg.svd(p @ u @ p, compute_uv=False)
        assert np.allclose(np.sort(sing[:-1]),
                           np.sort(.5/np.sin(np.pi*np.arange(1, m)/m)))
        c = coefficients(m)
        lag = np.arange(m)[None, :]-np.arange(m)[:, None]
        root = np.where(lag >= 0, c[lag], 0.)
        assert np.allclose(root @ root, u)
    print("block_covariances", cases, "centered_spectra", 63)
    print("T cap lower_B example_R example_B example_J best_block_upper_B")
    for t in (8, 32, 128, 512):
        for cap in sorted({1.5, 4., t/2, float(t)}):
            lo = lower_bound(t, cap)
            hi = upper_bound(t, cap)
            q = max(1, int(cap/(2*(1+np.log(t/cap)))))
            # Equal-size blocks up to rounding. Factor only one of each size.
            sizes = [len(v) for v in np.array_split(np.arange(t), q)]
            if cap == t:
                r, b, joint = t, 0., t
            else:
                by_size = {n: costs(block(n, q/cap)) for n in set(sizes)}
                r = b = joint = 0.
                for n in sizes:
                    s, tail, local = by_size[n]
                    joint = max(joint, r+local)
                    b = max(b, tail)
                    r += s
            assert lo <= b+1e-7 and lo <= hi+1e-7
            assert joint <= r+b+1e-7 and r <= cap+1e-7
            print(t, cap, *(f"{v:.6f}" for v in (lo, r, b, joint, hi)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
