"""Finite-field helper and key for the discrete experiment.

Reference implementation, not constant time. No authentication or key storage.
The passive-view theorem and the bounded-noise theorem have different premises.
"""
from functools import reduce
from operator import xor

N, R, K = 64, 16, 32
SIZES = (N, 96)


def _multiply(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        if a & 256:
            a ^= 0x11B
        b >>= 1
    return result


M = tuple(bytes(_multiply(i,j) for j in range(256)) for i in range(256))
INV = (0,) + tuple(row.index(1) for row in M[1:])


def powers(a, count):
    values = []
    z = 1
    for _ in range(count):
        values.append(z)
        z = M[z][a]
    return values


def matrix(points, height):
    return list(zip(*(powers(a,height) for a in points)))


V = {n:matrix(tuple(range(1,n+1)),R+K) for n in SIZES}


def dot(a,b):
    if len(a)!=len(b):
        raise ValueError("different lengths")
    return reduce(xor,(M[i][j] for i,j in zip(a,b)),0)


def public_helper(raw):
    if not isinstance(raw,bytes) or len(raw) not in SIZES:
        raise ValueError("use 64 or 96 bytes")
    return bytes(dot(row,raw) for row in V[len(raw)][:R])


def derive(raw):
    if not isinstance(raw,bytes) or len(raw)!=N:
        raise ValueError("exactly 64 raw bytes required")
    out = bytes(dot(row,raw) for row in V[N])
    return out[:R],out[R:]


def solve(rows, rhs):
    """Solve a square system, returning None on a singular matrix."""
    n = len(rhs)
    if len(rows)!=n or any(len(row)!=n for row in rows):
        raise ValueError("bad matrix")
    a = [list(row)+[b] for row,b in zip(rows,rhs)]
    for i in range(n):
        pivot = next((j for j in range(i,n) if a[j][i]),None)
        if pivot is None:
            return None
        a[i],a[pivot] = a[pivot],a[i]
        scale = M[INV[a[i][i]]]
        a[i] = [scale[x] for x in a[i]]
        for j in range(n):
            if j!=i and a[j][i]:
                scaled = M[a[j][i]]
                a[j] = [x^scaled[y] for x,y in zip(a[j],a[i])]
    return [row[-1] for row in a]


def multiply_by_linear(poly,a):
    nxt = [0]*(len(poly)+1)
    for i,x in enumerate(poly):
        nxt[i] ^= M[x][a]
        nxt[i+1] ^= x
    return nxt


def repair(observation, helper):
    """Recover the raw symbols from an observation with None for known erasures.

    Assumes an unchanged helper and 2*unknown_errors + erasures <= 16.
    Outside this radius a returned word can be incorrect.
    """
    points = tuple(range(1, len(observation)+1))
    if len(observation) not in SIZES or not isinstance(helper,bytes) or len(helper)!=R:
        raise ValueError("expected 64 or 96 observations and a 16-byte helper")
    if any(v is not None and (type(v) is not int or not 0<=v<=255) for v in observation):
        raise ValueError("a symbol must be a byte or None")
    lost = [i for i,v in enumerate(observation) if v is None]
    e = len(lost)
    if e>R:
        raise ValueError("too many erasures")
    y = bytes(0 if v is None else v for v in observation)
    received_helper = public_helper(y)
    delta = [a^b for a,b in zip(helper,received_helper)]
    # Annihilate the known erasures before locating unknown symbol errors.
    eraser = [1]
    for i in lost:
        eraser = multiply_by_linear(eraser,points[i])
    clean = [dot(eraser,delta[j:j+e+1]) for j in range(R-e)]
    for u in range((R-e)//2+1):
        coeff = solve([clean[i:i+u] for i in range(u)],clean[u:2*u])
        if coeff is None:
            continue
        poly = coeff+[1]
        if any(dot(poly,clean[j:j+u+1]) for j in range(len(clean)-u)):
            continue
        roots = [i for i,p in enumerate(points)
                 if i not in lost and not dot(poly,powers(p,u+1))]
        if len(roots)!=u:
            continue
        indices = lost+roots
        values = solve(matrix([points[i] for i in indices],len(indices)),
                       delta[:len(indices)])
        if values is None:
            continue
        candidate = bytearray(y)
        for i,v in zip(indices,values):
            candidate[i] ^= v
        raw = bytes(candidate)
        if public_helper(raw)==helper:
            return raw
    raise ValueError("no word within the specified radius")
