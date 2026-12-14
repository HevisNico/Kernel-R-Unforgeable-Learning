"""Exact privacy bounds for the covariance used in check_training.py."""

from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from certify import covariance, enclose, ldl


def inverse_unit_lower(lower):
    n = len(lower)
    out = [[Q(i == j) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i):
            out[i][j] = -sum(lower[i][k]*out[k][j] for k in range(j, i))
    return out


def certify_training():
    t, h, eta, c = 32, 4, Q(1, 8), Q(3, 5)
    lam = (1-c)/h
    g = (h-1)*eta**2/h
    k = covariance(t, 0)
    avg = [[c*k[i][j]+lam*(i == j) for j in range(t)] for i in range(t)]
    lower, diag = ldl(avg)
    w = inverse_unit_lower(lower)
    assert all(w[i][j] <= 0 for i in range(t) for j in range(i))
    precision = [[sum(w[a][i]*w[a][j]/diag[a] for a in range(max(i, j), t))
                  for j in range(t)] for i in range(t)]
    joint, after = [], []
    for cut in range(1, t+1):
        p = [sum(row[:cut]) for row in precision[:cut]]
        assert all(0 <= v <= 1/lam for v in p)
        joint.append((1-g)*sum(p)+cut*g/lam)
        after.append(sum(sum(row[:cut])**2/d for row, d
                         in zip(w[cut:], diag[cut:], strict=True)))
    assert max(joint) == joint[-1] < Q(10188, 1000)
    assert max(after) < Q(245, 100)
    assert max(joint) < 12
    log2_lower = 2*sum(Q(1, (2*i+1)*3**(2*i+1)) for i in range(6))
    print("T=32 H=4 radius=1/8 covariance_share=3/5")
    print("all 496 strict lower entries nonpositive, all 528 prefix row sums in [0,10]")
    print("bound last_active lower upper_exclusive (units of 10^-9)")
    for name, vals, bits in (("joint", joint, 383), ("after", after, 93)):
        price = max(vals)
        cut = vals.index(price)+1
        print(name, cut, *enclose(price))
        print(name+"_rho", cut, *enclose(price/96))
        assert price/(384*log2_lower) < Q(bits, 10000)
        print(name+"_bits <", f"0.{bits:04d}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    certify_training()
