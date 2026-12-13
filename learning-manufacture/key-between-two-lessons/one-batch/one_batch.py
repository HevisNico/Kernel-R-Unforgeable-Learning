"""One-batch linear map for the conditional scalar observation model.

All inputs in the test harness are synthetic. No physical leakage, entropy
or resistance to active interference is inferred from this computation.
"""
from fractions import Fraction
from math import comb, log2

N, K, T = 5072, 4864, 16
MASK = (1 << K) - 1


def need(ok, message):
    if not ok:
        raise ArithmeticError(message)


def generator():
    # Build GF(2^13) with x^13 + x^4 + x^3 + x + 1 and verify the full orbit.
    size = 8191
    powers = []
    x = 1
    for _ in range(size):
        powers.append(x)
        x <<= 1
        if x > size:
            x ^= 0x201b
    need(x == 1 and set(powers) == set(range(1, size+1)), "field orbit")
    logs = {v: i for i,v in enumerate(powers)}

    def mul(a,b):
        return 0 if not a or not b else powers[(logs[a]+logs[b]) % size]

    roots = {(i << j) % size for i in range(1,2*T+1) for j in range(13)}
    need(len(roots) == N-K, "root count")
    g = [1]
    for i in sorted(roots):
        h = [0] + g
        for j,c in enumerate(g):
            h[j] ^= mul(c,powers[i])
        g = h
    need(set(g) == {0,1} and g[0] == g[-1] == 1, "binary polynomial")
    for i in range(1,2*T+1):
        a = 0
        for c in reversed(g):
            a = mul(a,powers[i]) ^ c
        need(a == 0, "missing consecutive root")
    return sum(c << j for j,c in enumerate(g))


G = generator()
SHIFTS = tuple(j for j in range(N-K+1) if G >> j & 1)


def apply(word):
    # Output coordinate i is the dot product with x^i g(x).
    out = 0
    for shift in SHIFTS:
        out ^= word >> shift
    return out & MASK


def project(block):
    need(len(block)*8 == N, "expected 634 bytes")
    return apply(int.from_bytes(block,"little")).to_bytes(K//8,"little")


def lift(delta):
    # Solve the triangular system with the top N-K coordinates zero.
    need(len(delta)*8 == K, "expected 608 bytes")
    z = int.from_bytes(delta,"little")
    step = 1
    while step < K:
        # In characteristic two, g(S)^step equals g(S^step) for powers of two.
        y = 0
        for j in SHIFTS:
            if j*step >= K:
                break
            y ^= z >> (j*step)
        z = y
        step *= 2
    raw = z.to_bytes(N//8,"little")
    need(project(raw) == delta, "right inverse")
    return raw


def check():
    need(G.bit_length() == N-K+1 and G & 1, "degree and rank")
    print("Generator",hex(G))
    print("PASS  Full field orbit, 208 roots, 32 consecutive roots, rank 4864")
    # A basis input at j contributes the reversed polynomial aligned at j.
    rev = int(format(G,"b")[::-1],2)
    for j in range(N):
        need(apply(1 << j) == (((rev << j) >> (N-K)) & MASK), "basis")
    for j in range(K):
        lift((1 << j).to_bytes(K//8,"little"))
    print("PASS  All 5072 input columns and 4864 right-inverse basis cases")
    rho = Fraction(1,400)
    bound = 15 * rho**T * (1+rho)**N / comb(2*T+1,T)
    need(2**146 * bound < 1, "TV bound")
    print("PASS  Conditional key TV upper bound < 2^-146 at rho <= 1/400")
    print("Negative log2 of upper bound =",format(-log2(bound),".6f"))


if __name__ == "__main__":
    check()
