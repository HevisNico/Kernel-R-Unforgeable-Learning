"""Finite checks for the polynomial-radius proof.

Dense arrays make it possible to compare the local update with an independent
box optimizer and exact spectral quantities on small graphs. The calculations
test the estimates, not the limiting theorem or the runtime of a local reader.
"""
from itertools import combinations

import numpy as np
from scipy.optimize import minimize

STEPS, TRIALS = 48, 8192
TOL, SAMPLE_TOL = 3e-8, .03


def examples(rng):
    # The isolate and disconnected graphs test the matrix construction directly.
    # The full algorithm can handle sufficiently small components separately.
    yield 'isolate', 1, [], .15, 5
    yield 'pair', 2, [(0, 1)], .7, 1
    yield 'star', 10, [(0, v) for v in range(1, 10)], .24, 5
    yield 'cycle', 13, [(i, (i+1) % 13) for i in range(13)], .04, 8
    yield 'tree', 15, [((i-1)//2, i) for i in range(1, 15)], .19, 7
    edges = list(combinations(range(6), 2)) + list(combinations(range(6, 10), 2))
    yield 'two+isolate', 11, edges, .12, 12
    yield 'bridge', 10, edges + [(2, 6)], .31, 10
    pairs = [p for p in combinations(range(17), 2) if rng.random() < .22]
    yield 'irregular', 17, pairs, .45, 15


def matrices(P, g, t, z):
    M = P + g*np.diag(z)
    A = np.linalg.matrix_power(M, t)
    s = np.sum(A*A, axis=1)
    F = np.sum(A*(M @ A))/((2*t+1)*g) + np.sum((1-z)**2)/2
    return M, A, s, F


def reference(P, g, t):
    """Solve the original box program without the proposed diagonal iteration."""
    n = len(P)

    def evaluate(x):
        _, _, s, F = matrices(P, g, t, x)
        return F, x+s-1

    opt = minimize(evaluate, np.zeros(n), method='L-BFGS-B', jac=True,
                   bounds=[(0., 1.)]*n,
                   options={'ftol': 1e-15, 'gtol': 1e-13, 'maxiter': 1000})
    assert opt.success, opt.message
    # Refine the interior equations to keep the Bregman test accurate.
    from scipy.optimize import root
    x = root(lambda z: evaluate(z)[1], opt.x, tol=1e-12).x
    assert np.max(abs(x-opt.x)) < 1e-6
    assert x.min() >= -TOL and x.max() <= 1+TOL
    x = np.clip(x, 0, 1)
    assert np.max(abs(evaluate(x)[1])) < TOL
    return x, matrices(P, g, t, x)


def clock_kernel(A):
    raw = A*A
    c = np.maximum(1, raw.sum(axis=1))
    K = raw/(c[:, None]*c[None, :])
    activity = K.sum(axis=1)
    assert K.min() >= 0 and activity.min() > 0 and activity.max() <= 1+TOL
    assert np.max(abs(K.T-K)) < TOL
    assert np.max(abs((1-activity)+K.sum(axis=0)-1)) < TOL
    assert np.sum(raw-K) <= 2*np.sum(c-1)+TOL
    return K


def draw(K, clocks):
    activity = K.sum(axis=1)
    p = K/activity[:, None]
    inv = np.full_like(p, np.inf)
    np.divide(1., p, out=inv, where=p > 0)
    times = clocks[:, None, :]*inv[None, :, :]
    winner = np.argmin(times, axis=2)
    winner[-np.expm1(-times.min(axis=2)) > activity] = len(K)
    for i, row in enumerate(K):
        counts = np.bincount(winner[:, i], minlength=len(K)+1)
        law = np.append(row, 1-activity[i])
        assert np.max(abs(counts/TRIALS-law)) < SAMPLE_TOL
    return winner


def check_powers(M, A, M0, A0, m, g, gap):
    """Compare trace and scalar Bregman divergences even for noncommuting M, M0."""
    n = len(M)
    a, U = np.linalg.eigh(M)
    b, V = np.linalg.eigh(M0)
    assert min(a.min(), b.min()) > -TOL
    a = np.maximum(0, a[:, None])
    b = np.maximum(0, b[None, :])
    weights = (U.T @ V)**2
    scalar = a**m-b**m-m*b**(m-1)*(a-b)
    power = (a**(m/2)-b**(m/2))**2
    assert np.all(power <= scalar + TOL*(1+power))
    trace = np.trace(np.linalg.matrix_power(M, m)-np.linalg.matrix_power(M0, m)
                     -m*np.linalg.matrix_power(M0, m-1) @ (M-M0))
    assert np.isclose(np.sum(weights*scalar), trace, atol=TOL, rtol=TOL)
    assert trace/n <= m*g*gap + TOL
    L = np.linalg.norm(A-A0)/np.sqrt(n)
    assert L <= (m*g*gap+1e-13)**((m-1)/(2*m)) + TOL
    return L


def check(problem, rng):
    name, n, edges, g, t = problem
    graph = np.zeros((n, n))
    for i, j in edges:
        assert i != j and not graph[i, j]
        graph[i, j] = graph[j, i] = 1
    degree = graph.sum(axis=1)
    P = np.eye(n)-(np.diag(degree)-graph)/(2*max(1, degree.max()))
    m = 2*t+1
    C = 2*(1+m*g)*(3+m*g/2)
    x, (M0, A0, _, optimum) = reference(P, g, t)
    K0 = A0*A0
    z = np.zeros(n)
    initial = matrices(P, g, t, z)[3]
    clocks = rng.exponential(size=(TRIALS, n))
    ideal = draw(K0, clocks)
    for k in range(STEPS+1):
        M, A, s, F = matrices(P, g, t, z)
        gap = (F-optimum)/n
        assert -TOL <= gap <= 2*C/(k+2)+TOL and F <= initial+TOL
        assert np.mean((x-z)**2) <= 2*gap + TOL
        assert np.linalg.matrix_power(M, m).trace() <= n*(1+m*g/2)+TOL
        L = check_powers(M, A, M0, A0, m, g, max(0., gap))
        K = clock_kernel(A)
        row_error = abs(K-K0).sum(axis=1)
        assert np.mean(row_error) <= 3*L*(2+L)+TOL
        if k in (0, 8, STEPS):
            changed = np.mean(draw(K, clocks) != ideal, axis=0)
            assert np.all(changed <= 3*row_error + SAMPLE_TOL)
        if k == STEPS:
            break

        grad = z+s-1
        H = 2*(1+m*g)*(1+s)
        assert H.mean() <= C + TOL
        nxt = np.clip(z-grad/H, 0, 1)
        d = nxt-z
        assert np.max(abs(d)) <= .5/(1+m*g)+TOL
        # The Hessian row sum at a point of the segment has a closed form.
        for u in (0., .5, 1.):
            Mt = M + u*g*np.diag(d)
            hsum = 1+(m-1)*g*np.diag(np.linalg.matrix_power(Mt, m-2))
            assert np.all(hsum <= H + TOL)
        new = matrices(P, g, t, nxt)[3]
        model = F + grad@d + .5*H@(d*d)
        assert new <= model + TOL and model <= F + TOL
        rho = 2/(k+2)
        assert (new-optimum)/n <= (1-rho)*gap + .5*C*rho**2+TOL
        z = nxt

    # Stress the two-sided normalization separately, outside the zero-start run.
    altered = matrices(P, g, t, np.full(n, .95))[1]
    clipped = int(np.sum((altered*altered).sum(axis=1) > 1+TOL))
    draw(clock_kernel(altered), clocks)
    print(f'{name:12s} {n:2d} {len(edges):3d} {t:2d} {x.mean():.5f} '
          f'{z.mean():.5f} {clipped:3d}')
    return clipped


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    print('Graph         n   E  T optimum final   rescaled')
    rng = np.random.default_rng(20261229)
    cases = list(examples(rng))
    count = sum(check(problem, rng) for problem in cases)
    assert count > 0
    print(f'{len(cases)} graphs, {STEPS} diagonal updates per graph.')
    print('Mean gains compared with the box optimizer. The last column counts')
    print(f'{count} rescaled rows in the separate high-gain stress test.')
    print('Descent, objective gap, trace, Bregman and kernel bounds passed.')
    print(f'{TRIALS} coupled races per tested kernel, absolute tolerance {SAMPLE_TOL}.')
