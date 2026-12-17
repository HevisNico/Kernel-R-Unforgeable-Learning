"""Local Choi bounds from shots or normalized panels. Requires Python 3.10+ and NumPy.

See tomography.pdf (Proposition 5 on p. 32 and estimates on pp. 46-47) and tomography-guide.md.
A site is numbered from 0. Arrays use all references before all outputs.
"""
import argparse
import csv
import json
from math import log, log2, sqrt
from pathlib import Path
import numpy as np


def _balls(n, edges, radius):
    if not isinstance(radius, int) or radius < 0 or not isinstance(n, int) or n < 1:
        raise ValueError("Invalid graph order or radius")
    adj = [{i} for i in range(n)]
    for i, j in edges:
        if i not in range(n) or j not in range(n) or i == j:
            raise ValueError("Invalid graph edge")
        adj[i].add(j)
        adj[j].add(i)
    balls = [{i} for i in range(n)]
    for _ in range(radius):
        balls = [set().union(*(adj[i] for i in b)) for b in balls]
    return balls


def z_witness(shots, edges, radius, pairs, alpha=0.05):
    """Lower confidence bound on D(J || reverse(J))/n from independent Z shots.

    shots has 2*n columns, outcomes in {0, 1}. Fix pairs before looking at data.
    Graph and radius must bound the actual cones. No noise rate is needed.
    """
    s = np.asarray(shots)
    if s.ndim != 2 or not s.shape[0] or not s.shape[1] or s.shape[1] % 2:
        raise ValueError("Expected a nonempty array with 2*n columns")
    if not np.all((s == 0) | (s == 1)):
        raise ValueError("Z outcomes must be 0 or 1")
    if not 0 < alpha < 1 or len(pairs) == 0:
        raise ValueError("Need a failure probability and a nonempty pair list")
    n = s.shape[1] // 2
    balls = _balls(n, edges, radius)
    used = set()
    signs = 1 - 2*s.astype(float)
    obs = []
    eps = sqrt(2*log(4*len(pairs)/alpha)/len(s))
    total = 0.
    for i, j in pairs:
        left = [i] if isinstance(i, (int, np.integer)) else list(i)
        right = [j] if isinstance(j, (int, np.integer)) else list(j)
        if (not left or not right or set(left) == set(right)
                or len(set(left)) != len(left) or len(set(right)) != len(right)
                or any(k not in range(n) for k in left+right)):
            raise ValueError("Use two distinct nonempty site sets without repetitions")
        cone = set().union(*(balls[v] for v in left+right))
        if cone & used:
            raise ValueError("Pair cones overlap. Use a preselected disjoint list.")
        used.update(cone)
        def corr(a, b):
            return float(np.mean(np.prod(signs[:, a+[n+k for k in b]], axis=1)))
        fwd, rev = corr(left, right), corr(right, left)
        delta = max(0., abs(fwd-rev)-2*eps)
        total += delta**2
        obs.append(dict(supports=[left, right], forward=fwd, reverse=rev))
    return dict(n=n, shots=len(s), confidence=1-alpha, coefficient_error=eps,
                lower_bits_per_site=total/(2*n*log(2)), pairs=obs)


def reverse(J):
    """Swap reference and output after the full ordinary transpose."""
    d = int(round(sqrt(J.shape[0])))
    if J.shape != (d*d, d*d):
        raise ValueError("Reference and output dimensions must match")
    return J.T.reshape(d, d, d, d).transpose(1, 0, 3, 2).reshape(J.shape)


def reduced(J, sites, keep):
    """Trace out all but the ordered list keep in a sites-qubit state."""
    keep = list(keep)
    if len(set(keep)) != len(keep) or any(j not in range(sites) for j in keep):
        raise ValueError("Invalid ordered list of qubits")
    order = keep + [i for i in range(sites) if i not in keep]
    d, k = 2**len(keep), 2**(sites-len(keep))
    t = J.reshape([2]*(2*sites)).transpose(order+[i+sites for i in order])
    return np.trace(t.reshape(d, k, d, k), axis1=1, axis2=3)


def panel_bounds(n, edges, radius, eta, panels, radii=None):
    """Interval for final qubit depolarization with shrinkage eta in (0,1).

    panels maps each ordered tuple F of a partition to a normalized Choi
    estimate in order A_F, B_F. radii maps the same keys to simultaneous
    *full* trace-norm errors. Omission requests the exact-state calculation.
    This is numerical linear algebra, without interval rounding guarantees.
    """
    if not 0 < eta < 1:
        raise ValueError("Need depolarizing shrinkage strictly between 0 and 1")
    balls = _balls(n, edges, radius)
    if not panels or any(len(f) == 0 for f in panels):
        raise ValueError("Need nonempty parts")
    if sorted(i for f in panels for i in f) != list(range(n)):
        raise ValueError("Panel keys must partition all graph vertices")
    if radii is not None and set(radii) != set(panels):
        raise ValueError("Supply a simultaneous radius for every panel")
    ell = log2((1+3*eta)/(1-eta))
    lower = upper = estimate = 0.
    boundary = n
    for f, matrix in panels.items():
        w = len(f)
        J = np.asarray(matrix, dtype=complex)
        if J.shape != (4**w, 4**w) or not np.isfinite(J).all():
            raise ValueError("Wrong dimension or non-finite entry")
        if abs(np.trace(J)-1) > 1e-8 or np.linalg.norm(J-J.conj().T) > 1e-8:
            raise ValueError("Expected Hermitian, trace-one estimates")
        r = 0. if radii is None else float(radii[f])
        if r < 0 or not np.isfinite(r):
            raise ValueError("Invalid radius")
        if np.linalg.eigvalsh(J).min() < -r-1e-8:
            raise ValueError("Negative eigenvalue incompatible with radius")
        keep = [w+i for i, v in enumerate(f) if balls[v].issubset(f)]
        l = len(keep)
        if not l:
            continue
        boundary -= l
        Jrev = reverse(J)
        asym = .5*np.abs(np.linalg.eigvalsh(J-Jrev)).sum()
        idx = list(range(w)) + keep
        M, Mrev = (reduced(t, 2*w, idx) for t in (J, Jrev))
        lo = (1-eta)**l/2**(w+l)
        hi = (1+3*eta)**l/2**(w+l)
        e, U = np.linalg.eigh(M)
        if e.min() < lo-r-1e-8 or e.max() > hi+r+1e-8:
            raise ValueError("Incompatible spectrum. Check noise, radius and ordering.")
        logM = (U*np.log2(np.clip(e, lo, hi))) @ U.conj().T
        z = float(np.trace((M-Mrev) @ logM).real)
        err = r*l*ell + 4*r/(lo*log(2))
        cap = l*ell*min(1., asym+r)
        estimate += z
        lower += max(z-err, -cap)
        upper += min(z+err, cap)
    low = max(0., (lower-boundary*ell)/n)
    high = min(ell, (upper+boundary*ell)/n)
    if high < low-1e-7:
        raise ValueError("Inconsistent bounds. Check data and physical assumptions.")
    return dict(local_term=float(estimate/n), boundary_sites=boundary,
                lower_bits_per_site=float(low), upper_bits_per_site=float(max(low, high)))


def synthetic(seed=126, shots=4096, copies=4, eta=.8, rotate=True, masked=True):
    """Simulated Z shots for isolated triangles with common Pauli masks."""
    n = 3*copies
    edges = [(i, 3*(i//3)+(i+1) % 3) for i in range(n)]
    pairs = [[[i,i+1],[i+1,i+2]] for i in range(0,n,3)]
    setup = dict(edges=edges, radius=1, pairs=pairs if masked else edges[::3], alpha=.05)
    rng = np.random.default_rng(seed)
    x = rng.integers(0, 2, size=(shots, n))
    ideal = np.roll(x.reshape(shots, copies, 3), 1, axis=2).reshape(shots, n) if rotate else x
    # A fresh common X label per triangle. The Z mask phase is invisible
    # to this measurement. Do not omit the random phase in a quantum device.
    masks = np.repeat(rng.integers(0, 2, size=(shots, copies)), 3, axis=1) if masked else 0
    y = ideal ^ masks ^ (rng.random((shots, n)) < (1-eta)/2)
    return np.column_stack((x, y)), setup


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--demo", action="store_true", help="Run the synthetic experiment")
    parser.add_argument("--shots", type=Path, help="CSV file with a header, bits only")
    parser.add_argument("--setup", type=Path, help="JSON with edges, radius, pairs, alpha")
    args = parser.parse_args()
    if args.demo and not (args.shots or args.setup):
        print(json.dumps({tag: z_witness(x, **setup) for tag, (x, setup) in
                          (("masked_cycle", synthetic()),
                           ("masked_copy", synthetic(rotate=False)),
                           ("bare_cycle", synthetic(masked=False)),
                           ("bare_copy", synthetic(rotate=False, masked=False)))}, indent=2))
    elif not args.demo and args.shots and args.setup:
        with args.shots.open(encoding="utf-8-sig", newline="") as stream:
            rows = csv.reader(stream)
            header = next(rows, [])
            n = len(header)//2
            expected = [f"{letter}{i}" for letter in "AB" for i in range(n)]
            if header != expected:
                raise ValueError("Use the header A0,...,A(n-1),B0,...,B(n-1)")
            x = np.asarray([[int(v) for v in row] for row in rows])
            if x.ndim != 2 or x.shape[1] != len(header):
                raise ValueError("Data width disagrees with header")
        print(json.dumps(z_witness(x, **json.loads(args.setup.read_text())), indent=2))
    else:
        parser.error("Use --demo, or --shots and --setup together")


if __name__ == "__main__":
    main()
