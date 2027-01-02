"""A selected example on the scikit-learn handwritten digits, Python 3.10+.

Run with python3 -I -B digits.py, with numpy, scipy and scikit-learn installed.
No network access or file writes are needed. All image distances, graph solves
and decision certificates use integer arithmetic. The data are not bundled here.

Exploratory selection: we tried neighbourhood sizes, exposure sizes, smoothing
strengths, repetition counts, correction fractions and witnesses before choosing
this example. The certificates establish existence, not a population frequency
or a test of generalization to unseen images. The witness is transductive.

Class 8 has score one. B = I + L/2 uses the unnormalized graph Laplacian.
A fit minimizes sum_i (x_i - t_i)^2 + (1/2) sum_{edges} (x_i - x_j)^2.
Initially the four exposed sites have t=(1+r)/(2+r) in the positive run
and 1/(2+r) in its complement. Others have target 1/2. Future fits minimize
anew with target (9 S(x) + y)/10, S(v)=v^2/(v^2+(1-v)^2), and y in [0,1].
The stronger deletion protocol restricts the initial scores to the survivors
and uses the induced graph for every subsequent fit. No edges are added.
"""

from hashlib import sha256
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from sklearn.datasets import load_digits

if not __debug__:
    raise RuntimeError("Enable assertions.")

Q = 10**14
HALF = Q // 2
WITNESS = 519
# For each protocol: r*, entry generation, first loss of a positive decision
# at r*-1 under zero and true corrections, and nonzero z coordinates in
# units of 1/10000. These vectors are proposed witnesses, checked below.
FULL = (2, 12, 4, 4, {
    519: 8192, 529: 6878, 539: 7733, 561: 8104, 575: 8176, 576: 1298,
    578: 8097, 579: 8120, 599: 8173, 605: 7876, 607: 7855, 614: 7930,
    619: 7811,
})
REMOVED = (11, 17, 21, 22, {
    519: 8189, 529: 6308, 539: 7336, 576: 1154, 578: 7906, 599: 8013,
    605: 7501, 607: 7471, 614: 7554,
})


def graph():
    raw, labels = load_digits(return_X_y=True)
    ids = np.flatnonzero((labels == 3) | (labels == 8))
    X = raw[ids].astype(np.int64)
    assert np.array_equal(X, raw[ids]) and X.shape == (357, 64)
    assert X.min() >= 0 and X.max() <= 16
    y = (labels[ids] == 8).astype(np.int64)
    digest = sha256(np.column_stack((ids, X, y)).astype("<i4").tobytes()).hexdigest()
    print("Selected rows, SHA-256 of little-endian int32 [index, 64 pixels, 8 indicator]")
    print(digest)
    norm = (X*X).sum(axis=1)
    D = norm[:, None] + norm - 2*(X @ X.T)
    np.fill_diagonal(D, 10**9)
    # Rows are in original index order, so a stable sort handles ties.
    order = np.argsort(D, axis=1, kind="stable")
    A = np.zeros_like(D)
    A[np.arange(len(ids))[:, None], order[:, :3]] = 1
    A = np.maximum(A, A.T)
    j = ids.tolist().index(WITNESS)
    assert y[j] == 0
    chosen = [i for i in order[j] if i != j and y[i] == 0][:4]
    assert ids[chosen].tolist() == [579, 561, 575, 619]
    exposed = np.zeros(len(ids), dtype=bool)
    exposed[chosen] = True
    print("Witness index", WITNESS, "label 3. Exposed indices", ids[chosen].tolist())
    print("Squared distances to witness", D[j, chosen].tolist())
    return ids, y, exposed, csr_matrix(A)


def solve(A, low, high):
    """Enclose B^-1 t, given low <= Q*t <= high, by simultaneous iteration.

    The exact solution is in [0,1] by the maximum principle. Its coordinate
    equation (2+d_i)x_i = 2 t_i + sum_{j adjacent i} x_j preserves order.
    Hence every iteration encloses the same solution, even before convergence.
    Products in the sparse sums and updates fit signed int64. A is binary.
    """
    assert low.dtype == high.dtype == A.dtype == np.int64
    assert np.all((0 <= low) & (low <= high) & (high <= Q))
    assert (len(low)+3)*(Q+1) < 2**63
    denom = 2 + A.sum(axis=1).A1
    l, u = np.zeros_like(low), np.full_like(high, Q)
    for _ in range(256):
        l = (2*low + A @ l) // denom
        u = (2*high + A @ u + denom - 1) // denom
    assert np.all((0 <= l) & (l <= u) & (u <= Q))
    return l, u


def initial(A, exposed, r):
    # Half of the original target mass 2 is assigned to each class.
    l = np.full(len(exposed), HALF, dtype=np.int64)
    u = l.copy()
    l[exposed] = Q*(1+r)//(2+r)
    u[exposed] = (Q*(1+r)+1+r)//(2+r)
    return solve(A, l, u)


def target(v, y, upper):
    # Python arbitrary-precision integers are essential before division.
    h = v*v
    d = h + (Q-v)**2
    return (Q*(9*h+y*d) + (10*d-1 if upper else 0)) // (10*d)


def advance(A, bounds, y):
    low, high = bounds
    a = [target(int(v), int(t), False) for v,t in zip(low, y)]
    b = [target(int(v), int(t), True) for v,t in zip(high, y)]
    return solve(A, np.array(a, dtype=np.int64), np.array(b, dtype=np.int64))


def decimal(v):
    return f"{int(v)//Q}.{int(v)%Q:014d}"


def interval(l, u):
    return f"[{decimal(l)}, {decimal(u)}]"


def barrier(ids, A, certificate):
    """Verify Bz <= 0.9 S(z) at all sites by integer cross multiplication."""
    assert set(certificate) <= set(ids.tolist())
    z = np.array([certificate.get(int(i), 0) for i in ids], dtype=np.int64)
    assert np.all((0 <= z) & (z <= 10000))
    lhs = (2 + A.sum(axis=1).A1)*z - A @ z
    for v, w in zip(z.tolist(), lhs.tolist()):
        assert 10*w*(v*v+(10000-v)**2) <= 2*10000*9*v*v
    return z*(Q//10000)


def verify(full, remove, data):
    raw_ids, raw_y, exposed, A0 = full
    keep = ~exposed if remove else np.ones(len(exposed), dtype=bool)
    ids, y, A = raw_ids[keep], raw_y[keep], A0[keep][:, keep]
    r, entry, fail_zero, fail_true, certificate = data
    assert connected_components(A, directed=False, return_labels=False) == 1
    assert A.nnz//2 == (766 if remove else 781)
    j = ids.tolist().index(WITNESS)
    zero = np.zeros_like(y)
    z = barrier(ids, A, certificate)
    print("Induced graph" if remove else "Original graph", len(ids), "vertices,",
          A.nnz//2, "edges, connected. First permanent count", r)

    def start(count):
        return tuple(v[keep] for v in initial(A0, exposed, count))

    # Positive branch under the least favourable y=0. Monotonicity handles
    # every future and every larger r. Complementation gives the negative
    # branch under y=1, hence also for the same future y as the positive one.
    low, high = start(r)
    print("Witness at t=0", interval(low[j], high[j]))
    min_low = low.copy()
    for _ in range(entry):
        low, high = advance(A, (low, high), zero)
        min_low = np.minimum(min_low, low)
    assert np.all(low >= z)
    assert min_low[j] > HALF and z[j] > HALF
    print("Entry t =", entry, "witness", interval(low[j], high[j]))
    print("Witness lower bounds through entry and from entry:",
          decimal(min_low[j]), decimal(z[j]))
    permanent = np.minimum(min_low, z)
    sites = (permanent > HALF) & (~exposed[keep])
    assert np.all(y[sites] == 0) and sites[j]
    print("Certified unexposed 3s", ids[sites].tolist())
    print("Joint lower bound all generations", decimal(permanent[sites].min()))

    # No output is inherited in this control. Both branches merge.
    lower, upper = solve(A, y*Q, y*Q)
    assert upper[j] < HALF
    print("Full supervision, one fit, witness", interval(lower[j],upper[j]))

    # Minimality: the same inputs put both branches strictly below 1/2 at
    # r-1. For smaller r, the positive branch is bounded above by this one
    # and the negative branch by its own positive branch.
    for title, correction, time in (("zeros", zero, fail_zero),
                                    ("true labels", y, fail_true)):
        bounds = start(r-1)
        for _ in range(time):
            assert bounds[0][j] > HALF
            bounds = advance(A, bounds, correction)
        assert bounds[1][j] < HALF
        print("r =", r-1, title, "first failure t =", time,
              interval(bounds[0][j], bounds[1][j]))


def trajectory(data):
    """Cover paths plotted on the front page under true corrections."""
    ids, y, exposed, graph0 = data
    keep = ~exposed
    adj = graph0[keep][:, keep]
    j = ids[keep].tolist().index(WITNESS)
    curves = [tuple(v[keep] for v in initial(graph0,exposed,r)) for r in (10,11)]
    print("After removal, true corrections. Generation and score midpoints for r=10,11")
    for t in range(31):
        values = []
        for lo,hi in curves:
            assert hi[j]-lo[j] < 10**8
            values.append(f"{(int(lo[j])+int(hi[j]))/(2*Q):.7f}")
        print(t, *values)
        curves = [advance(adj,interval,y[keep]) for interval in curves]


if __name__ == "__main__":
    dataset = graph()
    verify(dataset, False, FULL)
    verify(dataset, True, REMOVED)
    trajectory(dataset)
