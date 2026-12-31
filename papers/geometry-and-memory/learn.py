"""Finite check of the unknown-dictionary construction on a regular graph.

The experiment uses short walks, finite gains and a small polynomial.
It exercises the algorithm but does not instantiate the asymptotic error bounds.
"""
from itertools import permutations
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import eigsh


def infer(edges, reports, shown, q, walk, rng):
    """No clean letters or unrevealed states are available here."""
    src, dst = edges.T
    valid = (shown[src] >= 0) & (shown[dst] >= 0)
    candidates = np.array(list(permutations(range(q))))
    # Empirical minimization separates by letter. The common scale cancels.
    m = len(edges)
    codes = np.empty((m, q, q), dtype=int)
    for symbol in range(q):
        keep = valid & (reports == symbol)
        hits = (candidates[:, shown[src]].T == shown[dst, None]) & keep[:, None]
        codes[:, symbol] = candidates[np.argmax(walk @ hits, axis=1)]
    # An edge selects the interpretation of a random nearby centre.
    chosen = np.array([rng.choice(m, p=row) for row in walk])
    transports = codes[chosen, reports]
    return transports, codes


def audit_risk(edges, observed, states, codes, walk):
    src, dst = edges.T
    # Loss indexed by (centre, test edge). Computed only by the auditor.
    loss = codes[:, observed, states[src]] != states[dst]
    first = (walk * loss.T).sum(axis=1).sum()
    second = (walk * loss).sum(axis=1).sum()
    assert abs(first-second) < 1e-8
    return first


def kernel(n, edges, degree, g, t, rounds):
    """Run the local diagonal updates, testing the normalized kernel each time."""
    i, j = edges.T
    P = np.eye(n)*.5
    P[i, j] = P[j, i] = 1/(2*degree)
    x = np.zeros(n)
    m = 2*t + 1
    for step in range(rounds + 1):
        A = np.linalg.matrix_power(P + g*np.diag(x), t)
        s = (A*A).sum(axis=1)
        c = np.maximum(1, s)
        K = A*A / (c[:, None]*c[None, :])
        recall = 1 - K.sum(axis=1)
        assert np.min(recall) > -1e-12
        assert np.max(abs(recall+K.sum(axis=0)-1)) < 1e-12
        if step < rounds:
            diagonal = 2*(1+m*g)*(1+s)
            x = np.clip(x + (1-x-s)/diagonal, 0, 1)
    return x


def readout(edges, transports, shown, q, degree, x, alpha, g, ell):
    """Apply the block connection operator using sparse neighbour products."""
    n = len(shown)
    i, j = edges.T
    u = (q*i[:, None] + np.arange(q)).ravel()
    v = (q*j[:, None] + transports).ravel()
    adj = sparse.csr_matrix((np.ones(len(u)), (u, v)), shape=(q*n, q*n))
    B = sparse.eye(q*n)*.5 - (adj+adj.T)/(2*degree)
    inv = sparse.diags(np.repeat((x+g)**(-.5), q))
    C = inv @ (B + g*g*sparse.eye(q*n)) @ inv
    R = (1+g*g)/g
    assert 0 < 3*ell*g/(8*R) < 1  # binomial cutoff is zero
    T = sparse.eye(q*n) - C/R
    values = (shown[:, None] == np.arange(q)).astype(float).ravel()/alpha
    start = values*np.repeat(np.sqrt(x+g), q)
    out = start.copy()
    for _ in range(ell):
        out = T @ out
    # Independent spectral check on the leading mode.
    d, w = eigsh(T, k=1, which='LA', v0=np.ones(q*n))
    assert 0 < d[0] <= 1+1e-10
    assert abs(w[:, 0]@out - d[0]**ell*(w[:, 0]@start)) < 1e-7
    return (inv @ out).reshape(n, q).argmax(axis=1), B


def main():
    rng = np.random.default_rng(20261229)
    n, q, degree = 384, 3, 12
    edges = np.array([(i, (i+s) % n) for s in (1, 17, 43, 62, 91, 137)
                      for i in range(n)])
    m = len(edges)
    src, dst = edges.T
    assert len(set(map(tuple, np.sort(edges, axis=1)))) == m
    incidence = sparse.csr_matrix((np.ones(2*m), (edges.ravel(), np.repeat(np.arange(m),2))),
                                  shape=(n, m))
    line = incidence.T @ incidence - 2*sparse.eye(m)
    P = sparse.eye(m) + (line - sparse.diags(np.asarray(line.sum(axis=1)).ravel()))/(4*degree)
    walk = np.eye(m)
    for _ in range(18):
        walk = P @ walk
    assert np.allclose(walk, walk.T) and np.allclose(walk.sum(axis=1), 1)
    states = rng.integers(q, size=n)
    delta = (states[dst]-states[src]) % q
    changed = np.arange(20)  # contiguous, fixed before the masks
    labels = delta.copy()
    labels[changed] = (labels[changed]+1) % q
    alpha, g, ell = .20, .12, 170
    masks = rng.random((2, n)) < alpha
    training, reading = np.where(masks, states, -1)
    x = kernel(n, edges, degree, g, 8, 24)
    print(f'Mean gain after 24 diagonal updates: {x.mean():.5f}.')
    X = (states[:, None] == np.arange(q)).astype(float).ravel()
    saved = None
    for rename in permutations(range(q)):
        observed = np.array(rename)[labels]
        transport, codes = infer(edges, observed, training, q, walk,
                                 np.random.default_rng(951))
        risk = audit_risk(edges, observed, states, codes, walk)
        violation = np.count_nonzero(transport[np.arange(m), states[src]] != states[dst])
        prediction, B = readout(edges, transport, reading, q, degree, x, alpha, g, ell)
        assert abs(X@(B@X) - violation/degree) < 1e-9
        if saved is not None:
            assert np.array_equal(transport, saved)
        saved = transport
    print(f'{n} vertices, {m} edges, {len(changed)} altered reports.')
    print('Training and reading pins:', *map(int, masks.sum(axis=1)))
    print('Six renamings produced identical adopted permutations.')
    print(f'Expected violations given training: {risk:.4f}. Observed: {violation}.')
    print(f'Correct readout scores before role selection: {(prediction==states).sum()}/{n}.')
    print('Exchange of risks, finite balance, transport energy and spectral check passed.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    main()
