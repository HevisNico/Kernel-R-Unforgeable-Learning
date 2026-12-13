"""An exact small comparison with three correlated public seeds."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def project(word, index):
    return (word & 1) ^ (((word >> 1) & index).bit_count() & 1)


def experiment():
    # The meter for each link uses that link's public rank. Exhaust every
    # pair of linear forms on a uniform seven-bit private source.
    n = 64
    ratios = {}
    for meter,seed in product(range(n),repeat=2):
        law = Counter((project(x,meter),project(x,seed)) for x in range(128))
        if meter == seed:
            assert law == {(0,0):64,(1,1):64}
        else:
            assert set(law.values()) == {32} and len(law)==4
        ratios[meter,seed] = len(law)//2
    # Given the public record and the meter results, the output is uniform
    # over a Cartesian product with 1 or 2 points per link.
    counts = Counter()
    for a,b,c in product(range(n),repeat=3):
        other = b^c,a^c,a^b
        assert other[0]^other[1]^other[2]==0
        counts[ratios[a,other[0]]*ratios[b,other[1]]*ratios[c,other[2]]] += 1
    distance = sum(Q(num, n**3)*(1-Q(size,8)) for size,num in counts.items())
    assert distance == Q(7,512)
    direct = Q(7,8)
    assert direct == 1-Q(ratios[0,0]**3,8)
    print("PASS 262144 public triples, all 4096 pairs of meter and extraction forms")
    print("Three-link distance using other ranks",distance,"versus local reuse",direct)
    print("CONTROL One meter bit chosen after learning the extraction seed can reveal the output")


if __name__ == "__main__":
    experiment()
