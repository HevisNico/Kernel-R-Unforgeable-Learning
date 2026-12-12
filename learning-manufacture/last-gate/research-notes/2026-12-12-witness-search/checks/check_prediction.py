"""Finite checks for Section 7 and global prediction.
Python 3.12 and NumPy. Uses exact fraction-free integer elimination.
"""
from itertools import combinations, permutations
from math import gcd
from random import Random

import numpy as np


def group():
    perms = [p for p in permutations(range(5))
             if sum(p[i] > p[j] for i, j in combinations(range(5), 2)) % 2 == 0]
    index = {x:i for i, x in enumerate(perms)}
    assert len(perms) == 60 and perms[0] == tuple(range(5))
    return np.array([[index[tuple(a[i] for i in b)] for b in perms] for a in perms])


def determinant(A):
    a = [[int(v) for v in row] for row in A]
    sign, last, n = 1, 1, len(a)
    for k in range(n-1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if k != pivot:
            sign *= -1
            a[k], a[pivot] = a[pivot], a[k]
        lead = a[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                val = a[i][j]*lead - a[i][k]*a[k][j]
                a[i][j], residue = divmod(val, last)
                assert residue == 0
            a[i][k] = 0
        last = lead
    return sign*a[-1][-1]


def determinants(stream, mul):
    values = []
    inv = (mul == 0).argmax(axis=1)
    for _ in range(6):
        rows = []
        for _ in range(59):
            v = np.eye(1, 60, dtype=np.int64)[0]
            for _ in range(5):
                a, b = stream.sample(range(60), 2)
                v = v[mul[:, inv[a]]] - v[mul[:, inv[b]]]
            assert v.sum() == 0
            rows.append(v[1:])
        values.append(determinant(rows))
    print("Signed integer determinants", *values, sep="\n")
    print("GCD", gcd(*values))
    assert gcd(*values) == 1
    return values


def rank_and_representation(A, targets, p):
    # Simultaneously reduce the original rows and track their coefficients.
    nrows, ncols = A.shape
    M = np.column_stack((A, np.eye(nrows, dtype=np.int64))) % p
    r = 0
    pivots = []
    for j in range(ncols):
        pos = np.flatnonzero(M[r:,j])
        if not len(pos):
            continue
        i = r+int(pos[0])
        M[[r,i]] = M[[i,r]]
        M[r] = (M[r] * pow(int(M[r,j]), -1, p)) % p
        factors = M[:, j].copy()
        factors[r] = 0
        M = (M - factors[:,None]*M[r]) % p
        pivots.append(j)
        r += 1
    coeffs = targets[:,pivots] @ M[:r,ncols:] % p
    assert np.all((coeffs @ A - targets) % p == 0)
    return r, coeffs


def cyclic(stream):
    n, t = 49, 240100
    selected = 2*n
    host = np.array([stream.sample(range(n),9) for _ in range(t)], dtype=np.int16)
    A = np.zeros((selected,n),dtype=np.int64)
    A[np.arange(selected)[:,None],host[:selected]] = 1
    assert np.all(A.sum(axis=1) == 9)
    eye = np.eye(n,dtype=np.int64)
    targets = eye-eye[0]
    rank = []
    reps = {}
    for p in (2,3,5):
        r, reps[p] = rank_and_representation(A,targets,p)
        rank.append(r)
    print("Ranks modulo 2, 3 and 5", rank)
    assert rank == [49,48,49]
    residual = (targets - reps[2] @ A) // 2
    _, correction = rank_and_representation(A,residual,2)
    reps[4] = (reps[2]+2*correction) % 4
    coeffs = (45*reps[4] + 40*reps[3] + 36*reps[5]) % 60
    assert np.all((coeffs @ A - targets) % 60 == 0)
    words = np.random.default_rng(42).integers(0,60,size=(n,5000))
    y = A @ words % 60
    recovered = (coeffs @ y + words[:1]) % 60
    assert np.array_equal(recovered,words)
    print("Requested letters matched", int((recovered[:7]==words[:7]).sum()))
    print("All letters matched", int((recovered==words).sum()), "on", words.shape[1], "words")


def shortcut(mul):
    """Test order-sensitive formulas of A shortcut in Section 7."""
    from fractions import Fraction as F
    rng = Random(93482)
    inv = (mul == 0).argmax(axis=1)
    # The following are unnormalized group-algebra sums. Project by qP.
    q = len(mul)
    basis = np.eye(q, dtype=object)
    def conv(a, b):
        return a @ b[mul[inv,:]]
    def center(a):
        return q*a - a.sum()
    def power(a, t):
        b = basis[0]
        for _ in range(t):
            b = conv(b, a)
        return b

    tests = 0
    for _ in range(24):
        z = [rng.randrange(q) for _ in range(80)]
        signs = [rng.choice([-1,1]) for _ in z]
        v = sum((c*basis[g] for c,g in zip(signs,z)))
        # tr(L_v P) = q*v[0] - sum(v), prior to normalization by n.
        assert center(v)[0] == sum(c*(q*int(g==0)-1) for c,g in zip(signs,z))
        w = center(power(v, 8))
        masks = [rng.sample(range(len(z)),rng.randrange(1,11)) for _ in range(5)]
        prefix = basis[0]
        for j in range(6):
            wf = center(conv(prefix,power(v,8-j)))
            assert np.array_equal(conv(wf,power(v,j)),conv(prefix,w))
            tests += 1
            if j < 5:
                block = sum((basis[z[i]] for i in masks[j]))
                prefix = conv(prefix,block)
    print("Centered identities", tests)
    # Finite check of the normal closure used for separation.
    for h in range(1,q):
        generators = set(map(int,mul[inv,mul[h,:]]))
        reached = {0}
        queue = [0]
        while queue:
            x = queue.pop()
            for g in generators:
                y = int(mul[x,g])
                if y not in reached:
                    reached.add(y)
                    queue.append(y)
        assert len(reached) == 60
    print("Nonidentity elements with full normal closure", q-1)
    assert F(1,60) - F(1,100) == F(1,150)
    assert F(5,7)-F(2,3) == F(1,21)
    assert 19*F(5,7)-14 == -F(3,7)
    assert 2*F(8,25)-F(2,3) == -F(2,75)
    assert F(8,25)-F(2,3)+F(2,7) == -F(32,525)
    assert F(8,25)/16 == F(1,50)
    assert F(2,7)/8 == F(1,28)
    assert F(8,25)-F(2,7) == F(6,175)
    assert F(1,2)+F(3,14) == F(5,7)
    print("Rational exponent and score checks passed")


def curve_controls():
    # A finite translation and averaging check, without a sampling-rate claim.
    # GF(16) = GF(2)[T] / (T^4 + T + 1), represented by 4-bit integers.
    def times(a,b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a & 16:
                a ^= 19
        return result

    q, m = 16, 8
    for a in range(1,q):
        assert len({times(a,b) for b in range(q)}) == q
    def H(x,y):
        return y ^ times(x,x) ^ x
    def p(x,y):
        return times(3,x) ^ times(7,y) ^ 4
    def gamma(t):
        return t,times(t,t)^t
    def lift(x,y,lam):
        return p(x,y)^times(lam,H(x,y))
    plane = [(x,y) for x in range(q) for y in range(q)]
    assert sum(H(x,y)==0 for x,y in plane)==q
    # At every fixed point the block is uniform over the m positions
    # off the curve. On the curve all translations have the same slot.
    for x,y in plane:
        values = [lift(x,y,lam)%m for lam in range(q)]
        if H(x,y):
            assert [values.count(j) for j in range(m)] == [q//m]*m
        else:
            assert len(set(values))==1
    assert all(H(*gamma(t))==0 for t in range(q))
    print("GF(16) common points 16, balanced off-curve points 240")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    stream = Random(125038)
    determinants(stream,group())
    cyclic(stream)
    shortcut(group())
    curve_controls()
