"""Small independent checks for channels.tex. Requires only NumPy."""
from functools import reduce, lru_cache
from itertools import permutations, product, combinations

import numpy as np


def kron(matrices):
    return reduce(np.kron, matrices)


def choi(kraus):
    # Reference first, normalized. Rows of a Kraus matrix are outputs.
    vectors = np.array([a.T.reshape(-1) for a in kraus])
    return vectors.T @ vectors.conj() / kraus[0].shape[1]


def marginal(kraus, site, n):
    # Form a separate Kraus operator for each value of the traced outputs.
    ks = []
    for a in kraus:
        b = a.reshape([2] * n + [-1])
        ks.extend(np.moveaxis(b, site, -2).reshape(-1, 2, 2**n))
    return ks


def dilation(ks):
    d = ks[0].shape[1]
    c = np.block([[sum(np.outer(k[i].conj(), k[j]) for k in ks)
                   for j in range(2)] for i in range(2)])
    swapped = choi(ks).reshape(d, 2, d, 2).transpose(1, 0, 3, 2)
    assert np.allclose(c, d * swapped.reshape(2*d, 2*d).T, atol=1e-12)
    w, u = np.linalg.eigh(c)
    assert w.min() > -1e-10
    root = (u * np.sqrt(np.maximum(w, 0))) @ u.conj().T
    # Output, environment, new register, old register.
    v = root.reshape(2, d, 2, d).transpose(2, 0, 1, 3)
    flat = v.reshape(-1, d)
    assert np.linalg.norm(flat.conj().T @ flat - np.eye(d)) < 1e-10
    return v


def assemble(vs, order):
    d = vs[0].shape[-1]
    # The unmeasured environment includes the final register.
    words = list(product(range(2), repeat=len(vs)))
    ks = []
    for env in words:
        values = []
        for output in words:
            a = np.eye(d)
            for i in order:
                a = vs[i][output[i], env[i]] @ a
            values.append(a)
        ks.extend(np.array(values).transpose(1, 0, 2))
    return np.array(ks)


def trace_norm(x):
    return np.linalg.svd(x, compute_uv=False).sum()


def channel_test():
    n = 3
    d = 2**n
    rng = np.random.default_rng(42)
    u, _ = np.linalg.qr(rng.normal(size=(d, d)) + 1j*rng.normal(size=(d, d)))
    damping = [np.diag([1, np.sqrt(.7)]), np.array([[0, np.sqrt(.3)], [0, 0]])]
    phase = [np.sqrt(.6)*np.eye(2), np.sqrt(.4)*np.diag([1, -1])]
    erase = [np.array([[1, 0], [0, 0]]), np.array([[0, 1], [0, 0]])]
    for last in ([np.eye(2)], erase):
        ks = [kron(k) @ u for k in product(damping, phase, last)]
        target = choi(ks)
        local = [marginal(ks, i, n) for i in range(n)]
        vs = [dilation(a) for a in local]
        # Corrupt the first response with a valid channel on a reused input.
        weight = 1e-4
        wrong = [np.sqrt(1-weight)*a for a in local[0]]
        wrong.extend(np.sqrt(weight)*a for a in local[1])
        approx = [dilation(wrong)] + vs[1:]
        t = d*trace_norm(choi(wrong)-choi(local[0]))
        root = vs[0].transpose(1, 2, 0, 3).reshape(2*d, 2*d)
        shift = (approx[0]-vs[0]).transpose(1, 2, 0, 3).reshape(2*d, 2*d)
        assert np.linalg.norm(root @ shift, ord="fro") <= t + 1e-12
        assert np.linalg.norm(shift, ord=2)**2 <= t + 1e-12
        for order in permutations(range(n)):
            true, est = assemble(vs, order), assemble(approx, order)
            assert trace_norm(choi(true) - target) < 1e-8
            dev = np.linalg.norm((true-est).reshape(-1, d), ord=2)
            err = trace_norm(choi(est)-target)
            assert dev <= np.sqrt(2*t) + 1e-10
            assert err <= 2*dev + 1e-8
            assert err <= 3*2*t + 1e-8
    print("2 complex three-qubit devices x 6 orders, exact Choi and linear stability checks passed")


def phase_test():
    # Exhaust the labels in the Choi-copy lower bound. Construct the
    # extremal two-string inputs and independent normalized Choi overlaps.
    count = 0
    for n in range(1, 6):
        a = 16*(1/32)/n
        labels = list(product((-1, 1), repeat=n))
        diagonals = [kron([np.array([1., np.exp(1j*a*v)]) for v in z]) for z in labels]
        for (z, u), (w, v) in combinations(zip(labels, diagonals), 2):
            h = sum(i != j for i, j in zip(z, w))
            overlap = abs(u.conj() @ v) / 2**n
            assert np.isclose(overlap, np.cos(a)**h, rtol=1e-12)
            i = sum((x > y) << (n-j-1) for j, (x, y) in enumerate(zip(z, w)))
            k = sum((x < y) << (n-j-1) for j, (x, y) in enumerate(zip(z, w)))
            assert i != k
            x, y = u[[i, k]] / np.sqrt(2), v[[i, k]] / np.sqrt(2)
            dist = trace_norm(np.outer(x, x.conj()) - np.outer(y, y.conj()))
            assert np.isclose(dist, 2*np.sin(h*a), rtol=1e-12)
            assert dist >= 4*h*a/np.pi
            count += 1
    print(f"Product phases, {count} Choi overlaps and two-string distances passed")


def ordered_sets(n):
    for size in range(2, n+1):
        for sites in combinations(range(n), size):
            for i in range(1, size):
                for j in range(i, size):
                    yield sites[:i], sites[i:j], sites[j:]


def cmi(entropy, a, b, c):
    return entropy(a+b) + entropy(b+c) - entropy(b) - entropy(a+b+c)


def cnot_test():
    # Build the pure Choi vector and take Schmidt decompositions directly.
    n = 7
    psi = np.zeros([4]*n)
    for x in product(range(2), repeat=n):
        y = list(x)
        for offset in (-1, 1):
            for i in range(1, n, 2):
                y[i+offset] ^= x[i]
        psi[tuple(2*a+b for a, b in zip(x, y))] = 2**(-n/2)

    @lru_cache(None)
    def entropy(t):
        if len(t) > n//2:
            return entropy(tuple(j for j in range(n) if j not in t))
        a = np.moveaxis(psi, t, range(len(t))).reshape(4**len(t), -1)
        p = np.linalg.eigvalsh(a @ a.T)
        p = p[p > 1e-12]
        return -p @ np.log2(p)

    count = 0
    for a, b, c in ordered_sets(n):
        if any(b[i+3] == b[i]+3 for i in range(len(b)-3)):
            assert abs(cmi(entropy, a, b, c)) < 1e-10
            count += 1
    assert abs(cmi(entropy, (0,), (2, 4), (6,)) - 1) < 1e-10
    print(f"Depth-two Choi vector, {count} separating buffers give 0 bits, retained targets give 1 bit")


def reset_test():
    # An irreversible circuit measures the inputs and copies neighbor XORs.
    # Grouped Choi state is diagonal with outcomes (input bit, output bit).
    n = 6
    delta = .6
    mass = np.zeros([4]*n)
    words = list(product(range(2), repeat=n))
    for x, y in product(words, repeat=2):
        ideal = [x[i] ^ x[i+1] for i in range(n-1)] + [x[-1]]
        h = sum(u != v for u, v in zip(ideal, y))
        index = tuple(2*u+v for u, v in zip(x, y))
        mass[index] = (delta/2)**h * (1-delta/2)**(n-h) / 2**n

    @lru_cache(None)
    def entropy(t):
        p = mass.sum(axis=tuple(i for i in range(n) if i not in t)).ravel()
        return -p @ np.log2(p)

    count = 0
    for a, b, c in ordered_sets(n):
        assert cmi(entropy, a, b, c) <= 8*(1-delta**2)**(len(b)//2) + 1e-10
        count += 1
    print(f"Measured XOR channel with final resets, {count} ordered CMI inequalities passed")


if __name__ == "__main__":
    channel_test()
    phase_test()
    cnot_test()
    reset_test()
