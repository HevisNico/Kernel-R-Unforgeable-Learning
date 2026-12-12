"""Finite checks for One public challenge. Python and NumPy."""
from collections import Counter
from itertools import product
from math import comb
from fractions import Fraction as F

from check_prediction import group

# GF(16), modulus X^4 + X + 1
def mul(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a <<= 1
        if a & 16:
            a ^= 19
        b >>= 1
    return c

K = range(16)
inv = {a: next(b for b in K if mul(a, b) == 1) for a in range(1, 16)}
def ev(p, x):
    s = 0
    for a in reversed(p):
        s = mul(x, s) ^ a
    return s

def sign(y, v):
    return (-1)**((y & v).bit_count() % 2)

def pw(x, i):
    return ev([0]*i + [1], x)

def trim(R):
    m = min(i for i, j in R)
    return {(i-m, j): c for (i, j), c in R.items()}

def step(R, b):
    T = {}
    for (i, j), c in R.items():
        for k in range(j+1):
            if comb(j, k) % 2:
                key = (i+k, k)
                T[key] = T.get(key, 0) ^ mul(c, pw(b, j-k))
    return trim({m: c for m, c in T.items() if c})

def roots(R, d):
    nodes = [((), trim(R))]
    width = max(j for i, j in R)
    for _ in range(d):
        more = []
        for prefix, T in nodes:
            p = [T.get((0, j), 0) for j in range(width+1)]
            assert any(p)
            for b in K:
                if ev(p, b) == 0:
                    more.append((prefix+(b,), step(T, b)))
        nodes = more
        assert len(nodes) <= width
    # After d steps the residual polynomial must vanish at V=0.
    return {p for p, T in nodes if all(j for i, j in T)}

def interpolate(pairs, d, D):
    mon = [(i, j) for j in range(D//d+1) for i in range(D-d*j+1)]
    assert len(mon) > len(pairs)
    piv = {}
    for x, v in pairs:
        row = [mul(pw(x, i), pw(v, j)) for i, j in mon]
        for j in range(len(mon)):
            if not row[j]:
                continue
            c = row[j]
            if j not in piv:
                piv[j] = [mul(t, inv[c]) for t in row]
                break
            row = [a ^ mul(c, b) for a, b in zip(row, piv[j])]
    sol = [0]*len(mon)
    sol[next(i for i in range(len(mon)) if i not in piv)] = 1
    for i in sorted(piv, reverse=True):
        for j in range(i+1, len(mon)):
            sol[i] ^= mul(piv[i][j], sol[j])
    return {m: c for m, c in zip(mon, sol) if c}

words = list(product(range(2), repeat=3))
tests = 0
for w in words:
    for v in words:
        s = sum(sign(y, ev(w, x) ^ ev(v, x)) for x in K for y in K)
        assert s == 16*sum(ev(w, x) == ev(v, x) for x in K)
        assert (s == 256 if w == v else 0 <= s <= 32)
    # The square (V + P_w(X))^2 has repeated roots.
    R = {(0, 2): 1, **{(2*i, 0): 1 for i, b in enumerate(w) if b}}
    assert roots(R, 3) == {w}
    for errors in range(8):
        for orientation in (1, -1):
            table = {(x, y): orientation*sign(y, ev(w, x) ^ int(x < errors))
                     for x in K for y in K}
            score = sum(sign(y, ev(w, x))*table[x,y] for x in K for y in K)
            assert score == orientation*16*(16-errors)
            out = set()
            for s in (1, -1):
                pairs = [(x, v) for x in K for v in K
                         if sum(s*table[x,y]*sign(y,v) for y in K) >= 4]
                if not pairs:
                    continue
                R = interpolate(pairs, 3, 8)
                out.update(roots(R, 3) & set(words))
            assert w in out
            tests += 1
print("Correlations 64, repeated roots 8, signed noisy tables", tests)

# Two-bit blocks in a four-bit toy mask. Check the Laplace bound exactly.
def weight(v):
    return int(bool(v & 3)) + int(bool(v & 12))

def masksum(x, y):
    return sum((sign(y, pw(x, i)) < 0) << i for i in range(4))

mu = Counter(masksum(x, y) for x in K for y in K)
lam = max(abs(F(sum(mu[v]*sign(v, h) for v in K), 256)) for h in range(1,16))
assert lam <= F(3,16)
law = [F(int(i == 0)) for i in K]
for t in range(1, 7):
    law = [sum(law[v ^ a]*F(mu[a], 256) for a in K) for v in K]
    for b in (F(1,4), F(1,2), F(9,10)):
        avg = sum(law[v]*b**weight(v) for v in K)
        assert avg <= ((1+3*b)/4)**2 + lam**t
print("Exact weighted mask comparisons", 18)

# Binary augmentation ideal powers of A5.
M = group().tolist()
assert len(M) == 60


def diff(a, g):
    v = a
    while a:
        b = a & -a
        v ^= 1 << M[b.bit_length()-1][g]
        a ^= b
    return v

basis = [(1 << j) ^ 1 for j in range(1,60)]
for d in range(2,19):
    piv = {}
    for g in range(60):
        for a in basis:
            v = diff(a,g)
            while v:
                j = v.bit_length()-1
                if j not in piv:
                    piv[j] = v
                    break
                v ^= piv[j]
    basis = list(piv.values())
    assert len(basis) == 59
print("A5 ideal ranks 59 through power", d)

# One forward bit, one feedback bit and one further forward bit. The decoder sees x and a private parity y.
# The encoder sees y. Enumerate all second replies and feedback rules.
trials = 0
for reply, feedback in product(range(16), range(256)):
    for x, y, a in product(range(2), repeat=3):
        def send(t):
            return (reply >> (2*y+t)) & 1
        def ask():
            return (feedback >> (4*x+2*y+a)) & 1
        def answer(t, m):
            return (-1)**(x*m ^ (y & t) ^ a ^ m)
        consistent = [(t, m) for t, m in product(range(2), repeat=2)
                      if ask() == t and send(t) == m]
        assert len(consistent) == 1
        assert sum(answer(t,m) for t,m in consistent) == answer(ask(),send(ask()))
        trials += 1
print("Feedback paths", trials)
