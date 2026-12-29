"""Exact path tests. Compare lag interpolation with the spatial product law.

The simulator sums over pairs of state histories by transfer along a path.
The decoder receives only the scalar lag queries and the observable rate.
"""
from fractions import Fraction as F
from itertools import product
from math import prod


def transform(pi, channel, rho):
    q = len(pi)
    states = range(q)
    pairs = list(product(states, repeat=2))
    mu = tuple(sum(pi[z]*channel(0, z)[k] for z in states)
               for k in range(len(channel(0, 0))))
    assert min(mu) > 0 and sum(mu) == 1
    for i in states:
        for k, mass in enumerate(mu):
            assert sum(pi[z]*channel(i, z)[k] for z in states) == mass
            assert sum(pi[z]*channel(z, i)[k] for z in states) == mass

    # Conditional mean of 1[Y_0=Y_l]/mu(Y_0) - 1 for two adjacent sites.
    gram = [[sum(a*b/p for a, b, p in zip(channel(x, z), channel(y, t), mu))-1
             for z, t in pairs] for x, y in pairs]
    rev = list(zip(*gram))
    tables = {}

    def query(path, lag):
        key = lag, path
        if key in tables:
            return tables[key]
        c = rho**lag
        law = [pi[x]*(c*(x == y)+(1-c)*pi[y]) for x, y in pairs]
        if not path:
            return law
        row = query(path[:-1], lag)
        columns = rev if path[-1] == '+' else gram
        ans = [mass*sum(p*t for p, t in zip(row, col))
               for mass, col in zip(law, columns)]
        tables[key] = ans
        return ans

    return lambda path, lag: sum(query(path, lag))


def read(query, path, rho):
    # Lagrange interpolation of the constant term after removing c^2.
    pts = [rho**j for j in range(1, len(path)+1)]
    return 1+sum(query(path, j+1)/c**2 *
                 prod(t/(t-c) for t in pts if t != c) for j, c in enumerate(pts))


def delta(n, index):
    return tuple(F(i == index) for i in range(n))


def difference(x, z):
    return delta(2, (x == 0) ^ (z == 0))


def mixed(x, z):
    # The high bit of the difference survives. The low bit may be erased.
    h, k = divmod(x ^ z, 2)
    return tuple(F((y//3 == h) and (y % 3 in (k, 2)), 2) for y in range(6))


def cross(x, z):
    return delta(2, (x >> 1) ^ (z & 1))


def cases():
    skew = (F(1, 2), F(1, 3), F(1, 6))
    flat = (F(1, 4),)*4
    tau = F(1, 3)
    correlated = tuple((1+tau if i in (0, 3) else 1-tau)/4 for i in range(4))
    yield "unequal hidden split", skew, difference, lambda p: 2
    yield "one persistent bit", flat, mixed, lambda p: 2+F(2, 2**len(p))
    yield "different coordinates", flat, cross, lambda p: 1+int(all(
        a != b for a, b in zip(p, p[1:])))
    yield "correlated coordinates", correlated, cross, lambda p: 1+tau**(2*sum(
        a == b for a, b in zip(p, p[1:])))


def indistinguishable():
    # A local conjugacy verifies the whole path law for any duration on an
    # arbitrarily large graph oriented from a left side to a right side.
    states = range(4)
    swap = lambda x: (x >> 1)+2*(x & 1)
    for rho in (F(1, 5), F(2, 3), F(9, 10)):
        def transition(i, j):
            return rho*(i == j)+(1-rho)/4
        for x, z in product(states, repeat=2):
            assert transition(x, z) == transition(swap(x), swap(z))
            assert delta(2, (x >> 1) ^ (z >> 1)) == cross(x, swap(z))
    print("Sink swaps preserve all transition and emission probabilities.")


if __name__ == "__main__":
    total = 0
    for name, pi, channel, formula in cases():
        for rho in (F(1, 2), F(3, 5)):
            probe = transform(pi, channel, rho)
            for length in range(1, 6):
                for p in product("+-", repeat=length):
                    path = ''.join(p)
                    b = read(probe, path, rho)
                    assert b == formula(path)
                    for lag in (1, 2, 3):
                        assert 1+probe(path, lag)/rho**(2*lag) >= b
                    total += 1
        print(f"{name:25} forward={read(probe,'+++++',rho)}  "
              f"alternating={read(probe,'+-+-+',rho)}  "
              f"one join={read(probe,'+-++-',rho)}")
    assert total == 496
    print(f"{total} exact interpolations at two rates. All path directions to length 5.")
    indistinguishable()
