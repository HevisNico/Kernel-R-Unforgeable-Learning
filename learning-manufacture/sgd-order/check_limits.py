"""High-precision checks of the limiting argument in theorem.md.

A 1-1-3 network, with all weights and biases trained. The third class has
training examples even when its initial output bias is very negative.
"""

from mpmath import mp

mp.dps = 210
M = mp.mpf
X = list(map(M, ("-1.1", "0.5", "1.2", "0.1")))
Y = [0, 1, 2, 0]
PROBE = M("-0.4")
RUN = [
    ((0, 1), M(1)/5),
    ((2,), M(1)/8),
    ((3, 1, 3), M(1)/10),
    ((0, 2), M(1)/7),
    ((3,), M(1)/9),
]
ACTIVATIONS = ("tanh", "sigmoid", "softplus", "silu", "gelu")


def activation(name, u):
    if name == "tanh":
        t = mp.tanh(u)
        return t, 1-t*t
    if name == "gelu":
        cdf = mp.erfc(-u/mp.sqrt(2))/2
        return u*cdf, cdf + u*mp.exp(-u*u/2)/mp.sqrt(2*mp.pi)
    s = mp.sigmoid(u)
    if name == "silu":
        return u*s, s+u*s*(1-s)
    if name == "sigmoid":
        return s, s*(1-s)
    if name == "softplus":
        return mp.log1p(mp.exp(u)), s
    raise ValueError(name)


def initial(name, s):
    # Hidden weight, hidden bias, limiting activation, signed amplitude.
    if name == "tanh":
        return -M("0.5"), s, 1, -2*mp.exp(-2*s)
    if name == "gelu":
        return 1/s, -s, 0, -mp.exp(-s*s/2)/mp.sqrt(2*mp.pi)
    return M(1), -s, 0, mp.exp(-s)*(-s if name == "silu" else 1)


def full_run(name, s, z, a):
    """Ordinary backpropagation. No approximate kernel is used in this run."""
    w, b, c, _ = initial(name, s)
    weight = [M(a), M(0), M(0)]
    bias = [z-a*c, M(0), M(-1200)]
    for batch, rate in RUN:
        dw = db = M(0)
        da, de = [M(0)]*3, [M(0)]*3
        for i in batch:
            h, dh = activation(name, w*X[i]+b)
            exps = [mp.exp(weight[k]*h+bias[k]) for k in range(3)]
            total = sum(exps)
            for k, e in enumerate(exps):
                r = (int(Y[i] == k) - e/total)*rate/len(batch)
                da[k] += h*r
                de[k] += r
                db += r*weight[k]*dh
                dw += X[i]*r*weight[k]*dh
        w, b = w+dw, b+db
        weight = [w0+u for w0, u in zip(weight, da, strict=True)]
        bias = [b0+u for b0, u in zip(bias, de, strict=True)]
    h, _ = activation(name, w*PROBE+b)
    return (weight[0]-weight[1])*h + bias[0]-bias[1]


def scaled_difference(name, size, z):
    s = M(size)
    amp = initial(name, s)[3]
    return (full_run(name, s, z, 1)-full_run(name, s, z, 0))/amp - mp.exp(PROBE)


def recurrence(name, z, profile=mp.exp):
    """Return the common correction D and both predicted positive tail sums."""
    c = int(name == "tanh")
    d = left = right = u = v = M(0)
    for batch, rate in RUN:
        lam = 2*(1+c*c)*rate
        y = sum((M(1), M(0), M("0.5"))[Y[i]] for i in batch)/len(batch)
        feature = sum(profile(X[i]) for i in batch)/len(batch)
        p = mp.sigmoid(z)
        d -= lam*p*(1-p)*(feature+d)
        left += lam*feature*mp.exp(u)
        right += lam*feature*mp.exp(v)
        z += lam*(y-p)
        u += lam*y
        v += lam*(1-y)
    return d, left, right


def main():
    z = M("0.25")
    for name in ACTIVATIONS:
        target = recurrence(name, z)[0]
        sizes = (8, 16, 24) if name == "gelu" else (10, 20, 40)
        errors = [abs(scaled_difference(name, s, z)-target) for s in sizes]
        print(name, "scales", *sizes, "errors", *(mp.nstr(e, 5) for e in errors))
        assert errors[0] > errors[1] > errors[2]
        # SiLU has a (1-x/s) correction and GELU has inverse powers of s.
        # Isolate feature-shape error by keeping the exact initial features.
        w, b, c, amp = initial(name, M(sizes[-1]))

        def actual(x):
            return (activation(name, w*x+b)[0]-c)/amp

        predicted = recurrence(name, z, actual)[0] + actual(PROBE) - mp.exp(PROBE)
        residual = abs(scaled_difference(name, sizes[-1], z) - predicted)
        print("  residual with finite-scale features", mp.nstr(residual, 5))
        assert residual < M("1e-12")
    for sign, target in zip((-1, 1), recurrence("tanh", z)[1:], strict=True):
        errors = [abs(-mp.exp(t)*scaled_difference("tanh", 60, M(t*sign))-target)
                  for t in (10, 20, 30)]
        print("logit sign", sign, "tail errors", *(mp.nstr(e, 5) for e in errors))
        assert errors[0] > errors[1] > errors[2]
        assert errors[2] < M("1e-9")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
