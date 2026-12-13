"""Small exact fields of order 3**m. Digits are constant coefficient first."""
from itertools import product


def irreducible(m):
    """Trial division by every monic polynomial up to half the degree."""
    for tail in product(range(3), repeat=m):
        if not tail[0]:
            continue
        f = tail + (1,)
        ok = True
        for d in range(1, m // 2 + 1):
            for low in product(range(3), repeat=d):
                g = low + (1,)
                a = list(f)
                for i in range(m, d - 1, -1):
                    t = a[i]
                    for j, b in enumerate(g):
                        a[i-d+j] = (a[i-d+j] - b*t) % 3
                if not any(a):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return f
    raise ArithmeticError("No irreducible polynomial")


class Field:
    def __init__(self, m):
        if m < 1:
            raise ValueError('positive dimension required')
        self.m = m
        self.q = 3**m
        self.ids = range(self.q)
        self.modulus = irreducible(m)
        self.digits = [tuple((a//(3**i)) % 3 for i in range(m)) for a in self.ids]
        self.add = [[sum((c+d) % 3 * 3**i for i, (c, d) in enumerate(zip(x,y)))
                     for y in self.digits] for x in self.digits]
        self.dot = [[sum(c*d for c, d in zip(x,y)) % 3
                     for y in self.digits] for x in self.digits]
        self.mul = [[self._multiply(x,y) for y in self.digits] for x in self.digits]
        self.neg = [self.mul[2][a] for a in self.ids]
        self.inv = [None] + [self.mul[a].index(1) for a in range(1,self.q)]

    def _multiply(self,x,y):
        buf = [0]*(2*self.m-1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                buf[i+j] += a*b
        for k in range(len(buf)-1, self.m-1, -1):
            t = buf[k]
            for j, c in enumerate(self.modulus):
                buf[k-self.m+j] -= t*c
        return sum(3**i * (a % 3) for i,a in enumerate(buf[:self.m]))

    def evaluate(self, poly, x):
        out = 0
        for a in reversed(poly):
            out = self.add[self.mul[out][x]][a]
        return out

    def power(self, a, i):
        v = 1
        while i:
            if i & 1:
                v = self.mul[v][a]
            a = self.mul[a][a]
            i //= 2
        return v

    def vector(self, n, x, t, z):
        """Expand a public index into the unmodified board's n+1 trits."""
        out = []
        p = 1
        for _ in range(n):
            out.append(self.dot[t][p])
            p = self.mul[p][x]
        return tuple(out) + (z,)
