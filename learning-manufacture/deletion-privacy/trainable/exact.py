"""Exact three-release certificates in Q(sqrt(6)). No numerical optimization."""

from itertools import product

import sympy as sp


a = sp.sqrt(6)
q = sp.Rational


def positive(x):
    """Decide the sign of a quadratic number using rational comparisons only."""
    x = sp.expand(sp.radsimp(x))
    v = x.coeff(a)
    u = sp.expand(x-v*a)
    assert u.is_Rational and v.is_Rational
    if u >= 0 and v >= 0:
        return bool(u+v > 0)
    if u <= 0 and v <= 0:
        return False
    return bool(u*u > 6*v*v) if u > 0 else bool(u*u < 6*v*v)


def pd(m):
    assert m == m.T
    for i in range(1, m.rows+1):
        assert positive(m[:i, :i].det())


def check():
    x, y, z = 8*a-19, 3*a-7, a-2
    k = sp.Matrix([[1, x, y], [x, 1, z], [y, z, 1]])
    pd(k)
    w = k.inv().applyfunc(sp.radsimp)
    u = sp.Matrix([[1, 1, 1], [0, 1, 1], [0, 0, 1]])
    weights = [(8-2*a)/15, (6+a)/30, (8+3*a)/30]
    alpha = (59+24*a)/75
    assert all(map(positive, weights)) and sp.expand(sum(weights)) == 1
    assert (w*u*sp.diag(*weights)*u.T*w).applyfunc(sp.expand).is_diagonal()
    for cut in range(1, 4):
        b = w[:cut, :cut]
        ones = sp.ones(cut, 1)
        rows = b*ones
        assert all(map(positive, rows))
        assert sp.expand((ones.T*rows)[0]-alpha) == 0
        # The scalar maximum at radius 1/4 occurs at aligned endpoints.
        for signs in product([-1, 1], repeat=cut):
            shift = ones+sp.Matrix(signs)/4
            gap = sp.expand(q(25, 16)*alpha-(shift.T*b*shift)[0])
            assert gap == 0 or positive(gap)
        # Vector certificate through radius 1/5.
        pd(6*sp.diag(*rows)-b)
    direction = sp.Matrix([-1, 2, -1])
    g = 5*sp.diag(*(w*sp.ones(3, 1)))-w
    assert positive(-(direction.T*g*direction)[0])
    # Toeplitz lower bound, including estimates with variance below one.
    lags = sp.Matrix([[0, 27, 36], [0, 54, 9], [0, -36, 36]])/49
    dual = lags*sp.diag(0, q(4, 7), q(3, 7))
    gram = dual*lags.T
    assert gram[0, 1]+gram[1, 2] == gram[0, 2] == 0
    assert 2*sp.trace(dual.T*u)-sp.trace(gram) == q(81, 49)
    assert positive(q(81, 49)-alpha)
    assert positive(2-q(81, 64)*alpha)
    print("T=3 H=1  alpha=(59+24*sqrt(6))/75")
    print("scalar endpoint checks 14  vector PSD checks 3")
    print("eta=1/8  optimum < 2 < stationary lower bound 6561/3136")
    print("eta=1/4  two-dimensional optimum > scalar optimum")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
