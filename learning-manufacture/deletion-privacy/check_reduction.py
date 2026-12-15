"""Numerical controls for the filtered Gram construction and its endpoints."""

import numpy as np

from frontier import costs


def reduction(sizes, rng):
    n = len(sizes)
    edges = np.cumsum([0]+sizes)
    m = edges[-1]
    # Build lower triangular X,C with one row per estimate and XC = I.
    x = np.zeros((n, m))
    c = np.zeros((m, n))
    for t, size in enumerate(sizes):
        left, right = edges[t:t+2]
        x[t, :right] = rng.normal(size=right)
        x[t] *= .8/np.linalg.norm(x[t])
        # Ensure a well-scaled diagonal block for these numerical examples.
        x[t, left] = .5
        col = x[t, left:right]
        c[left:right, :t+1] = rng.normal(size=(size, t+1))/5
        residual = np.eye(n)[t]-x[t] @ c
        c[left:right] += np.outer(col, residual)/(col @ col)
    assert np.max(np.linalg.norm(x, axis=1)) <= 1
    assert np.allclose(x @ c, np.eye(n), atol=1e-11)
    u = np.triu(np.ones((n, n)))
    d = c @ u
    assert np.allclose(x @ d, u, atol=1e-10)
    r = np.eye(m)-c @ x
    transform = np.zeros((m, m))
    estimate = np.zeros((m, n))
    for t in range(n):
        left, right = edges[t:t+2]
        dt = d[left:right]
        assert np.allclose(dt[:, t:], dt[:, t:t+1])
        # A Gram matrix of order T+1 in the time-t difference space.
        vectors = np.vstack((x[t:, left:right], dt[:, :t+1].T))
        gram = vectors @ vectors.T
        assert gram.shape == (n+1, n+1)
        assert np.linalg.eigvalsh(gram).min() > -1e-10
        basis = np.linalg.qr(c[left:right, t:t+1], mode="complete")[0]
        transform[left] = x[t]
        transform[left+1:right] = basis[:, 1:].T @ r[left:right]
        estimate[left, t] = 1
        assert np.allclose(transform[:right, right:], 0)
        assert np.linalg.matrix_rank(transform[:right, :right]) == right
    assert np.allclose(transform @ c, estimate, atol=1e-10)
    # Check every cut using a fresh conditional Gaussian calculation on
    # the transformed covariance, independent of the Gram norm formula.
    cov = transform @ transform.T
    gap = 0.
    for k in range(n):
        idx = edges[k+1]
        mu = estimate @ u[:, k]
        lhs = mu @ np.linalg.solve(cov, mu)
        gap = max(gap, abs(lhs-np.sum(d[:, k]**2)))
        if k+1 < n:
            bridge = np.linalg.solve(cov[:idx, :idx], cov[:idx, idx:])
            residual = mu[idx:]-bridge.T @ mu[:idx]
            conditional = cov[idx:, idx:]-cov[idx:, :idx] @ bridge
            extra = residual @ np.linalg.solve(conditional, residual)
            gap = max(gap, abs(extra-np.sum(d[idx:, k]**2)))
    assert gap < 1e-7
    return gap


def main():
    rng = np.random.default_rng(2026)
    cases = []
    for n in range(2, 10):
        for _ in range(12):
            cases.append(reduction(list(rng.integers(1, 5, n)), rng))
    print("filtered_systems", len(cases), "max_abs_error_below_1e-7", max(cases) < 1e-7)
    for cap in np.linspace(1.01, 2, 100):
        r, b, j = costs(np.array([[1., 2/cap-1], [2/cap-1, 1.]]))
        assert np.isclose(r, cap)
        assert np.isclose(b, (2-cap)**2/(4*(cap-1)))
        assert np.isclose(j, max(r, 1+b))
    print("two_release_endpoints", 100)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
