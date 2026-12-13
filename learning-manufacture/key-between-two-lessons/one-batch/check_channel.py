"""Small exact checks of the conditional Fourier bound and its limitations."""
from collections import Counter
from fractions import Fraction as Q
from math import comb, log2
from one_batch import N, need


def toy():
    # A [7,4,3] code. The shortened supports are disjoint across codewords.
    g = 0b1011
    def code(a):
        c = 0
        for i in range(4):
            if a >> i & 1:
                c ^= g << i
        return c

    def project(x):
        return sum((((g << i) & x).bit_count() & 1) << i for i in range(4))

    words = [code(a) for a in range(1,16)]
    need(Counter(c.bit_count() for c in words) == {3:7,4:7,7:1}, "weights")
    deleted = [c ^ (1 << j) for c in words for j in range(7) if c >> j & 1]
    need(len(deleted) == len(set(deleted)), "packing")

    # X is uniform and observed through seven independent binary symmetric
    # channels. For any received value, the posterior is a translate of
    # the error law. Translation of a linear output preserves TV to uniform.
    rho = Q(1,4)
    q = (1-rho)/2
    table = Counter()
    for x in range(128):
        w = x.bit_count()
        table[project(x)] += q**w * (1-q)**(7-w)
    need(sum(table.values()) == 1, "mass")
    for a in range(16):
        bias = sum(v*(-1)**((a & y).bit_count()) for y,v in table.items())
        need(bias == rho**code(a).bit_count(), "posterior Fourier coefficient")
    distance = sum(abs(v-Q(1,16)) for v in table.values())/2
    fourier = sum(rho**c.bit_count() for c in words)/2
    packing = rho*(1+rho)**7 / (2*comb(3,1))
    need(0 < distance <= fourier <= packing, "TV inequalities")
    print("PASS  Small code, all error strings, Fourier coefficients and shortened supports")
    print("TV =",distance,"Fourier bound =",fourier,"packing bound =",packing)

    # A joint observation can know an output parity while all input bits
    # are individually fair conditional on the observation.
    for known in range(2):
        possible = [x for x in range(128) if project(x) & 1 == known]
        need(len(possible) == 64, "balanced parity")
        for i in range(7):
            need(sum((x >> i) & 1 for x in possible) == 32, "individual fairness")
    print("CONTROL  A revealed output bit leaves every input bit individually fair")


def yield_bound():
    # Illustrative IID tapes only. Upper bound the left tail of Bin(n,9/128)
    # by its largest summand and a geometric sum, then take a union bound.
    n,k = 81920,N-1
    ratio = Q(119*k,9*(n-k+1))
    need(ratio < 1, "lower-tail ratio")
    mass = Q(comb(n,k)*9**k*119**(n-k),128**n)
    abort = 15*mass/(1-ratio)
    print("IID fixture only, probability of any short link at most",format(float(abort),".6g"))
    print("Negative log2 of abort upper bound =",format(-log2(abort),".6f"))


if __name__ == "__main__":
    toy()
    yield_bound()
