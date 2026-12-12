"""Fresh finite checks for State Production. Python 3.12 and NumPy, without -O."""
from fractions import Fraction as Fr
from itertools import combinations
from math import prod
import numpy as np


def vectors(n):
    return ((np.arange(1 << n)[:, None] >> np.arange(n)) & 1).astype(np.uint8)


def spaces(n, k):
    # All reduced row echelon bases of k-planes, in batches.
    for piv in combinations(range(n), k):
        free = [(i, j) for i in range(k) for j in range(piv[i]+1, n)
                if j not in piv]
        for lo in range(0, 1 << len(free), 2048):
            ids = np.arange(lo, min(lo+2048, 1 << len(free)))
            a = np.zeros((len(ids), k, n), dtype=np.uint8)
            a[:, np.arange(k), piv] = 1
            for b, (i, j) in enumerate(free):
                a[:, i, j] = (ids >> b) & 1
            yield a


def check_spaces():
    for m in (1, 2, 3):
        for k in (2*m+1, 2*m):
            totals = isotropic = multi = 0
            i, j, last = np.array(list(combinations(range(k), 3)), dtype=int).reshape(-1, 3).T
            for a in spaces(3*m, k):
                x, y, z = (a[:, :, offset::3] for offset in range(3))
                det = (x[:, i] * ((y[:, j]*z[:, last]) ^ (y[:, last]*z[:, j])) ^
                       y[:, i] * ((x[:, j]*z[:, last]) ^ (x[:, last]*z[:, j])) ^
                       z[:, i] * ((x[:, j]*y[:, last]) ^ (x[:, last]*y[:, j])))
                good = ~np.any(det.sum(axis=2) % 2, axis=1)
                # A product of block planes iff all single-block determinants vanish
                # at dimension 2m. Beyond dimension 2m that is impossible.
                split = ~np.any(det, axis=(1, 2))
                assert np.array_equal(good, split)
                if m == 3:
                    # Two outputs with columns (1,0), (1,1), (0,1).
                    # No binary linear combination has all three columns active.
                    together = ~np.any((det[:,:,0] ^ det[:,:,1]) |
                                       (det[:,:,1] ^ det[:,:,2]), axis=1)
                    assert np.array_equal(together, split)
                    multi += int(together.sum())
                totals += len(a)
                isotropic += int(good.sum())
            num = prod((1 << (3*m)) - (1 << j) for j in range(k))
            den = prod((1 << k) - (1 << j) for j in range(k))
            assert totals == num // den
            assert isotropic == (7**m if k == 2*m else 0)
            if m == 3:
                assert multi == isotropic
            print("m", m, "dimension", k, "subspaces", totals, "isotropic", isotropic)


def quadratic_correlation():
    # Evaluate all 2^15 homogeneous cross terms, then all 2^6 linear
    # parts via a Walsh transform. A constant only changes the sign.
    x = vectors(6)
    target = np.prod(x[:,:3], axis=1) ^ np.prod(x[:,3:], axis=1)
    pairs = np.stack([x[:,i]*x[:,j] for i,j in combinations(range(6),2)])
    q = (vectors(15) @ pairs) % 2
    w = 1 - 2*(q ^ target.astype(np.uint8)).astype(np.int16)
    for step in (1, 2, 4, 8, 16, 32):
        a = w.reshape(-1, 2, step)
        u, v = a[:,0,:].copy(), a[:,1,:].copy()
        a[:,0,:], a[:,1,:] = u+v, u-v
    assert w.size == 2**21 and np.abs(w).max() == 36
    print("Quadratics", w.size, "max correlation", str(np.abs(w).max()) + "/64")


def affine_branches():
    rng = np.random.default_rng(12811)
    x = vectors(7)
    base = np.column_stack((np.ones(len(x), dtype=np.uint8), x))
    eye = np.eye(8, dtype=np.uint8)
    tested = cells = 0
    for _ in range(100):
        p = 5
        inputs = [rng.integers(2, size=(2, 8+i), dtype=np.uint8) for i in range(p)]
        tail = rng.integers(2, size=(8, 8+p), dtype=np.uint8)
        out = rng.integers(2, size=(3, 8+p+4), dtype=np.uint8)

        def decode(wires):
            u = (wires @ tail.T) % 2
            terminal = u[:,0::2] * u[:,1::2]
            return np.column_stack((wires, terminal)) @ out.T % 2

        # Direct evaluation, then an independent symbolic simulation for each leaf.
        w, trace = base, []
        for gate in inputs:
            a, b = ((w @ gate.T) % 2).T
            trace.append(a)
            w = np.column_stack((w, a*b))
        direct = decode(w)
        branches = np.stack(trace, axis=1)
        cover = np.zeros(len(x), dtype=int)
        for choice in np.unique(branches, axis=0):
            forms = eye
            mask = np.ones(len(x), dtype=bool)
            for bit, gate in zip(choice, inputs):
                a, b = (gate @ forms) % 2
                mask &= (base @ a % 2 == bit)
                forms = np.vstack((forms, bit*b))
            assert np.array_equal(mask, np.all(branches == choice, axis=1))
            affine = base[mask] @ forms.T % 2
            assert np.array_equal(affine, w[mask])
            assert np.array_equal(decode(affine), direct[mask])
            cover += mask
            cells += 1
        assert np.all(cover == 1)
        tested += len(x)
    print("Producer/input pairs", tested, "nonempty leaves", cells)


def two_factor_code():
    # d=4, h=2. Elements 0,1,a,1+a in F4 with a^2 = a+1.
    table = np.array([[0,0,0,0], [0,1,2,3], [0,2,3,1], [0,3,1,2]])
    one = (1 << 16) - 1
    alpha = next(x for x in range(1 << 16) if min(x.bit_count(),
                 (x ^ one).bit_count()) >= 4)
    inner = np.array([[(v >> j) & 1 for j in range(16)]
                      for v in (0, one, alpha, one ^ alpha)], dtype=np.uint8)
    # Message basis 1, a, X, aX.
    outer = np.array([[1]*4, [2]*4, list(range(4)), table[2].tolist()])
    G = inner[outer].reshape(4, 64)
    G2 = np.kron(G, G)

    def distance(A):
        assert A[0].all()
        basis = [int.from_bytes(np.packbits(row).tobytes(), "big") for row in A]
        best, word = A.shape[1], 0
        # Consecutive Gray words differ at the least significant set bit of i.
        for i in range(1, 1 << len(A)):
            word ^= basis[(i & -i).bit_length()-1]
            best = min(best, word.bit_count())
        return best

    d, d2 = distance(G), distance(G2)
    assert d >= 8 and d2 == d*d
    rng = np.random.default_rng(12812)
    for _ in range(32):
        x = rng.integers(2, size=(3,64,64), dtype=np.uint8)
        fast = (G @ (x.sum(axis=0) % 2).astype(int) @ G.T) % 2
        full = np.tile(G2, (1,3)).astype(np.int64) @ x.ravel() % 2
        assert np.array_equal(fast.ravel(), full)
    print("Code distances", str(d)+"/64", str(d2)+"/4096", "repeated encodings", 32)


def one_gate_gap():
    # Relax a one-gate producer to independent quadratics on the two halves
    # of each affine cut of six bits. Enumerate all 63 directions and both sides.
    z = vectors(5)
    monomials = np.stack([*z.T, *(z[:,i]*z[:,j] for i,j in combinations(range(5),2))])
    phases = 1 - 2*((vectors(15) @ monomials) % 2).astype(np.int16)
    best_hits = 0
    for a in vectors(6)[1:]:
        idx = np.flatnonzero(a)[0]
        other = [j for j in range(6) if j != idx]
        w = np.zeros((32,6), dtype=np.uint8)
        w[:,other] = z
        hits = 0
        for bit in (0,1):
            w[:,idx] = bit ^ (z @ a[other] % 2)
            cubic = np.prod(w[:,:3], axis=1) ^ np.prod(w[:,3:], axis=1)
            target = 1 - 2*cubic.astype(np.int16)
            correct = (32 + int(np.abs(phases @ target).max()))//2
            assert correct <= 28
            hits += correct
        best_hits = max(best_hits, hits)
    assert best_hits == 56
    print("One-gate relaxation", 126, "affine halves, best", str(best_hits)+"/64")


def independent_class_model():
    # This is the independent reference law, not a random Kernel R host.
    x = vectors(9)
    u = np.prod(x.reshape(-1,3,3), axis=2).astype(np.uint8)
    A = np.array([[1,1,1], [1,0,1]], dtype=np.uint8)
    H = u @ A.T % 2
    labels = vectors(2)
    checks = 0
    for P in [np.eye(2, dtype=np.uint8)] + [a[None,:] for a in labels[1:]]:
        PH = H @ P.T % 2
        active = np.any(P @ A % 2, axis=0)
        first = np.flatnonzero(active)[0]
        short = u[:,np.arange(3) != first] @ A[:,np.arange(3) != first].T @ P.T % 2
        assert np.count_nonzero(np.all(short == PH, axis=1))*8 == 7*len(x)
        for mask in range(1,16):
            S = labels[[j for j in range(4) if (mask >> j) & 1]]
            shifts, counts = np.unique(S @ P.T % 2, axis=0, return_counts=True)
            out = PH ^ shifts[counts.argmax()]
            correct = sum(np.all(out == ((H ^ e) @ P.T % 2), axis=1).sum() for e in S)
            assert correct == counts.max()*len(x)
            checks += 1
    print("Projection and class-union examples", checks, "omitted-column success 7/8")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    assert Fr(4,7)-Fr(9,16) == Fr(1,112)
    assert 2*(Fr(4,7)-1)-3 == -Fr(27,7)
    check_spaces()
    quadratic_correlation()
    affine_branches()
    two_factor_code()
    one_gate_gap()
    independent_class_model()
