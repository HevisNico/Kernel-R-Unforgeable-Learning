"""Finite certificate for the three necessary equations on the punctured cone.

A key (i, j, h, b, a) represents s^i R^j C^h B^b A^a.
The last three exponents have weighted degree n = h + 2b + 4a.

>>> top_indices()
[4, 3, 2, 0, 0, -2, -3, -4]
>>> len(monomials(16))
25
"""

from functools import lru_cache
from fractions import Fraction
from math import comb

PRIME, OMEGA = 997, 304
N = 8
CAP = 3*N - 5
TARGETS = [(5, 1), (6, 1), (8, -2)]


def require(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


def inv(a):
    return pow(a, -1, PRIME)


def monomials(n):
    return [(n-4*a-2*b, b, a) for a in range(n//4+1)
            for b in range((n-4*a)//2+1)]


def degree(t):
    return t[-3]+2*t[-2]+4*t[-1]


def upper(k):
    return k+(k-2*(2*k % 3)-3*(k % 2))//6


def top_indices():
    return [upper(5-n) for n in range(1, N+1)]


def multiply(f, g):
    return [sum(f[i]*g[j-i] for i in range(j+1)) % PRIME
            for j in range(CAP+1)]


def divide(f, g):
    r = list(f)
    for i in range(CAP+1):
        r[i] = r[i]*inv(g[0]) % PRIME
        for j in range(i+1, CAP+1):
            r[j] -= r[i]*g[j-i]
    return r


def power(f, n):
    if n < 0:
        return divide(power(f, 0), power(f, -n))
    if n == 0:
        return [1]+[0]*CAP
    return multiply(power(f, n-1), f)


def series(c):
    x = [1]+[0]*CAP
    y = [1]+[0]*CAP
    for i in range(1, CAP+1):
        x[i] = 2*(1+c)*y[i-1]*inv(i) % PRIME
        y[i] = 3*c*multiply(x, x)[i-1]*inv(i) % PRIME
    h = [v*inv(i+1) % PRIME
         for i, v in enumerate(multiply(multiply(x, x), y))]
    # h = (x^3 - y^2)/(6s), with h(0) = 1.
    d = [j*h[j] for j in range(1, CAP+1)]+[0]
    log = [0]+[v*inv(j+1) % PRIME for j, v in enumerate(divide(d, h)[:-1])]
    return x, y, h, log


def initial(f, d):
    return {(d+i, j, 0, 0, 0): t*comb(i, j)*(-1)**(i-j) % PRIME
            for i, t in enumerate(f) for j in range(i+1) if t}


def plus(out, key, val):
    z = (out.get(key, 0)+val) % PRIME
    if z:
        out[key] = z
    else:
        out.pop(key, None)


def at_one(f):
    out = {}
    for (i, j, h, b, a), val in f.items():
        plus(out, (i, 0, h, b, a), val)
    return out


def product(f, g, d, limit):
    out = {}
    for (i, _, h, b, a), val in f.items():
        for (u, _, r, l, m), v in g.items():
            n = h+r+2*(b+l)+4*(a+m)
            if n <= limit and i+u+3*n <= d+CAP:
                plus(out, (i+u, 0, h+r, b+l, a+m), val*v)
    return out


def transform(f, d, n, terms):
    """Exponentiate one bracket. Terms store the two Euler derivatives."""
    out, row = f.copy(), f
    for j in range(1, N//n+1):
        nxt = {}
        factor = inv(6*j)
        for (i, r, h, b, a), val in row.items():
            weight = h+2*b+4*a+n
            if weight > N:
                continue
            for u, v, t, l, m, ds, dr in terms:
                if i+u-6+3*weight > d+CAP:
                    continue
                key = (i+u-6, r+v-1, h+t, b+l, a+m)
                plus(nxt, key, val*(r*ds-i*dr)*factor)
        for key, val in nxt.items():
            plus(out, key, val)
        row = nxt
    return out


def residuals(xx, yy, corrections, n):
    x, y = at_one(xx), at_one(yy)
    powers = {0: {(0, 0, 0, 0, 0): 1}, 2: x, 3: y}
    for i in range(4, max([m[0] for m in corrections]+[6])+1):
        powers[i] = product(x, powers[i-2], i, n)
    result = []
    for side, z in enumerate([powers[6], product(y, y, 6, n)]):
        out = {t: v for t, v in z.items() if degree(t) == n}
        for (j, h, b, a), pair in corrections.items():
            val = pair[side]
            if not val:
                continue
            m = n-h-2*b-4*a
            for (i, _, u, l, r), v in powers[j].items():
                if u+2*l+4*r == m and i+3*n <= 6+CAP:
                    plus(out, (i, 0, h+u, b+l, a+r), -val*v)
        result.append(out)
    return result


def solve():
    c = (-4-12*OMEGA)*inv(7) % PRIME
    require((OMEGA**2+OMEGA+1) % PRIME == 0 and c*(c+1) % PRIME)
    X, Y, H, log = series(c)
    xx, yy = initial(X, 2), initial(Y, 3)
    corrections, equations = {}, {}

    @lru_cache(None)
    def basis(k, i):
        f = multiply(power(X, 2*k % 3), power(Y, k % 2))
        return multiply(f, power(H, i-k))

    for n in range(1, N+1):
        k, lo = 5-n, 6-3*n
        lhs, rhs = residuals(xx, yy, corrections, n)
        require(all(t[0] >= lo for side in [lhs, rhs] for t in side))
        terms = []
        for m in monomials(n):
            def get(poly, i):
                return poly.get((i, 0)+m, 0)

            def regular(i):
                return (c*get(lhs, i)-(1+c)*get(rhs, i)) % PRIME

            lg = (get(rhs, 1)-get(lhs, 1))*inv(7) % PRIME if k == 0 else 0
            f = {j: lg*t % PRIME for j, t in enumerate(log) if lg and t}
            for i in range(lo, upper(k)+1):
                if i < 0 or i == 1:
                    target = -regular(i)*inv(i-k) % PRIME
                else:
                    # Three free coefficients. The other free entries are gauged away.
                    target = int((n, i) in [(1, 3), (2, 2), (4, 0)]
                                 and sum(m) == 1)
                diff = target-f.get(i, 0)
                if diff:
                    for j, val in enumerate(basis(k, i)[:lo+CAP-i+1]):
                        plus(f, i+j, diff*val)
            for i in range(lo, lo+CAP+1):
                ds = (i*f.get(i, 0)+(7*lg if i == 0 else 0)) % PRIME
                dr = ((i-k)*f.get(i, 0)+(lg if i == 0 else 0)) % PRIME
                if ds or dr:
                    terms.append((i, i-k)+m+(ds, dr))
                prev = (i-1)*f.get(i-1, 0)+(7*lg if i == 1 else 0)
                left = (get(lhs, i)+(1+c)*prev-dr) % PRIME
                right = (get(rhs, i)+c*prev-dr) % PRIME
                if i == 1 or i < 0:
                    if left or right:
                        equations.setdefault((n, i), {})[m] = (left, right)
                elif left or right:
                    corrections[(i,)+m] = (left, right)
        if n < N:
            xx = transform(xx, 2, n, terms)
            yy = transform(yy, 3, n, terms)
    return equations


def rank(rows):
    pivots = {}
    for row in rows:
        for i, v in enumerate(row):
            if not v:
                continue
            if i not in pivots:
                pivots[i] = [x*inv(v) % PRIME for x in row]
                break
            for j, w in enumerate(pivots[i]):
                row[j] = (row[j]-v*w) % PRIME
    return len(pivots)


def certificate(equations):
    rows = []
    for pair in TARGETS:
        coefficients = equations[pair]
        for u, v, w in monomials(16-pair[0]):
            rows.append([coefficients.get((i-u, j-v, k-w), (0, 0))[0]
                         for i, j, k in monomials(16)])
    return len(rows), len(rows[0]), rank(rows)


def doubling():
    """Exact reduction in X,z,L,w with w^2+w+1=0 and z^3=0.

    Store an ordinary polynomial by tuples of exponents. The X reduction
    uses X^3 = (-4-12w)/7 - LzX. The final test substitutes L.
    """
    def scalar(a):
        return {(0, 0, 0, 0): Fraction(a)}

    def add(*polys):
        out = {}
        for f in polys:
            for m, val in f.items():
                out[m] = out.get(m, 0)+val
        return {m: v for m, v in out.items() if v}

    def times(*polys):
        out = scalar(1)
        for f in polys:
            if isinstance(f, (int, Fraction)):
                f = scalar(f)
            new = {}
            for a, v in out.items():
                for b, w in f.items():
                    m = tuple(i+j for i, j in zip(a, b))
                    if m[1] < 3:
                        new[m] = new.get(m, 0)+v*w
            out = new
        return out

    x, z, l, w = [{tuple(int(i == j) for j in range(4)): 1}
                  for i in range(4)]
    c0 = add(scalar(Fraction(-4, 7)), times(Fraction(-12, 7), w))
    replace_x = add(c0, times(-1, l, z, x))
    replace_w = add(scalar(-1), times(-1, w))
    l0 = add(scalar(Fraction(4, 7)), times(Fraction(6, 7), w))

    def reduce_by(f, j, power, rule):
        out = {}
        while f:
            m, val = f.popitem()
            if m[j] < power:
                out[m] = out.get(m, 0)+val
            else:
                rem = list(m)
                rem[j] -= power
                f = add(f, times({tuple(rem): val}, rule))
        return add(out)

    d = times(4, add(times(x, x, x), times(z, x), scalar(1)))
    n = add(times(x, x, x, x), times(-2, z, x, x), times(-8, x), times(z, z))
    polynomial = add(times(n, n, n), times(l, z, n, d, d), times(-1, c0, d, d, d))
    r = reduce_by(reduce_by(polynomial, 0, 3, replace_x), 3, 2, replace_w)
    linear = times(Fraction(5184, 343), z, x,
                   add(times(71, l, w), times(-23, l), times(40, w), scalar(74)))
    require({m: v for m, v in r.items() if m[1] <= 1} == linear)
    r = reduce_by(reduce_by(r, 2, 1, l0), 3, 2, replace_w)
    require(r == times(Fraction(3888, 49), w, x, x, z, z))
    return True


def odd_coefficients():
    """Check (14) and the formal integral on the basis U=X^j.

    After factoring beta^(j+5/2), the integral has coefficient V.
    The term from a varying coefficient is V. The term from the
    moving root, with one fewer beta, is (j+5/2)*V.
    """
    for j in range(13):
        v = Fraction(2, 2*j+5)-Fraction(2, 2*j+3)
        require((j+Fraction(5, 2))*v == -Fraction(2, 2*j+3))
        require((2*j+5)*Fraction(2, 2*j+5) == 2)
        require((2*j+3)*Fraction(2, 2*j+3) == 2)
        if j == 0:
            require(v == -Fraction(4, 15))
    # For beta = epsilon + q_1 epsilon^(m-1), the two terms in the
    # pullback have the common factor epsilon^(m-1) z^2 dz wedge dq_1.
    require(-2 - 3*Fraction(-2, 3) == 0)
    return True


def main():
    require(all(PRIME % d for d in range(2, 32)))
    require(top_indices() == [4, 3, 2, 0, 0, -2, -3, -4])
    print("Prime", PRIME, "omega", OMEGA, "c", (-4-12*OMEGA)*inv(7) % PRIME)
    print("Last leading indices", top_indices())
    eqs = solve()
    expected = [[823, 511, 727, 879], [217, 386, 575, 459, 537, 400],
                [130, 183, 443, 890, 9, 471, 505, 4, 205]]
    for (n, i), wanted in zip(TARGETS, expected):
        row = [eqs[n, i].get(m, (0, 0))[0] for m in monomials(n)]
        require(row == wanted)
        print("Weight", n, "exponent", i, row)
    answer = certificate(eqs)
    require(answer == (33, 25, 25))
    print("Rows, columns, rank in weight 16", answer)
    require(doubling())
    print("Exact doubling remainder 3888 omega X^2 z^2 / 49")
    require(odd_coefficients())
    print("Odd coefficients through U=X^12 and local pullback verified")


if __name__ == "__main__":
    main()
