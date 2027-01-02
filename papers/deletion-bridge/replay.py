"""Direct SGD experiments. Requires NumPy. No stored model or external data."""
from math import acos, pi
import numpy as np


def train(kind, count, size, w):
    """Sum negative gradients over count highs and size-count lows."""
    if kind == "mean":
        return 2*count-size-size*w
    if kind == "square":
        return 3.6*count-.9*size - (.1*size+3.6*count)*w
    return (3*count/(1+np.exp(3*w)) - (size-count)/(1+np.exp(-w))
            - .25*size*w)


def run(kind, rng, runs=6000, b=4):
    # All three models have population Hessian 1 at the optimum 0.
    p, slope, sign = {"mean": (.5, 2., 0), "square": (.25, 3.6, -1),
                      "logit": (.25, 2., -1)}[kind]
    sigma = slope**2*p*(1-p)
    d = sign**2*sigma**2
    v = (b*sigma+2*d)/2
    u = d*(2/(b*(b-1))+1/b**2)/2
    s = np.arange(1, b)[:, None]
    k = np.minimum(s, s.T)*(b-np.maximum(s, s.T))
    g = s*(b-s)
    rho = float(g[0, 0])*u/v
    print(f"{kind}, B={b}, {runs} independent runs")
    print(f"limit var1={v*(b-1):.4f}, record fraction={rho:.5f}, "
          f"sign error={acos(rho**.5)/pi:.4f}")
    print("n       var1   cov.err  pair.err sign.err     fractions with 0,1,2,3 positive")
    x = np.zeros(runs)
    y = np.zeros((2, b-1, runs))
    last = np.zeros_like(y)
    visible = np.zeros(runs)
    prev_sum = np.zeros(runs)
    for i in range(1, 8193):
        h = (16+i)**(-.55)
        # Two independent uniform orders of the same high/low multiset.
        high = rng.random((b, runs)) < p
        total = high.sum(0)
        if i == 1:
            # Give rows public names by their draw indices, delete the
            # first s names. Their hidden order in group 1 is immaterial.
            first = np.cumsum(high[:-1], axis=0)
        else:
            shuffled = rng.permuted(high, axis=0)
            first = np.cumsum(np.stack([high[:-1], shuffled[:-1]]), axis=1)
            y += prev_h/b * train(kind, last+first, b, y)
        last = total-first
        x += h/b * train(kind, total, b, x)
        # Log statistic built independently of either replay.
        row_sum = slope*(total-b*p)
        row_sq = slope**2*(total*(1-2*p)+b*p*p)
        current = sign*((row_sum**2-row_sq)/(b*(b-1))-row_sum*prev_sum/b**2)
        visible = (1-h)*visible + h*h*current
        prev_sum = row_sum
        prev_h = h
        if i not in (128, 1024, 8192):
            continue
        endpoint = y + h/b * train(kind, last, b-s, y)
        out = b**2*(endpoint-x)/h**1.5
        pred = visible/h**1.5
        raw = out[0] @ out[0].T / runs
        pair = out[0] @ out[1].T / runs
        cov_err = abs(raw-v*k).max()/(v*k.max())
        pair_err = abs(pair-u*g*g.T).max()/(v*k.max())
        err = np.mean((out[0, 0]>0) != (pred>0))
        freq = np.bincount((out[0]>0).sum(axis=0), minlength=b)/runs
        print(f"{i:4} {raw[0,0]:9.4f}  {cov_err:.4f}   {pair_err:.4f}   {err:.4f}       "
              + " ".join(f"{r:.4f}" for r in freq))
        if i == 8192:
            assert max(cov_err, pair_err, abs(err-acos(rho**.5)/pi),
                       abs(freq-1/b).max()) < .12


if __name__ == "__main__":
    rng = np.random.default_rng(20270102)
    for model in ("mean", "square", "logit"):
        run(model, rng)
