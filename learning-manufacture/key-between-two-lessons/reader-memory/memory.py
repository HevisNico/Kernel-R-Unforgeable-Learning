"""Count distinguishable private states at the delayed public-choice boundary."""
from fractions import Fraction as Q
from math import comb
from itertools import product

from pinned import bounds, meters, pools, setup


def gcd_poly(a, b):
    while b:
        while a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length()-b.bit_length())
        a, b = b, a
    return a


def field(link):
    # Rabin's irreducibility criterion. The prime factors of 144 are 2 and 3.
    x = 2
    for i in range(1, 145):
        x = link.gf_mul(x, x)
        if i in (48, 72):
            assert gcd_poly(x ^ 2, link.F144) == 1
    assert x == 2 and link.F144.bit_length() == 145


def public_suffix(case, wanted):
    """Build passing continuations with the same prescribed seed on every edge."""
    pairs, remainder = divmod(case.blocks-case.n-1, 3)
    assert remainder == 0
    q, rem = divmod(pairs, 4)
    assert rem == 1
    hist = (q+1, q, q, q)
    T = pools.size(hist)
    step = sum(T**i for i in range(6))
    mod = 1 << case.k
    assert T > 2*mod and T % 2 == 0 and step % 2 == 1
    assert T**6 >= 1 << (case.k + 160)
    assert (mod-1)*step < T**6 - mod
    inverse = pow(step, -1, mod)
    anchors = bytes([1])*case.n + bytes(case.blocks-case.n)
    for s in sorted(wanted):
        meters.check_word(s, case.k)
        value = (s*inverse) % mod
        code = pools.Code(anchors, (hist,), value, T)
        record = pools.decode(code)
        assert record[:case.n] == bytes([1])*case.n and 1 not in record[case.n:]
        assert pools.encode(record) == code
        codes = dict.fromkeys(pools.EDGES, code)
        for e in pools.EDGES:
            v, total = pools.combine(codes, pools.pool(e))
            assert v == step*value and total == T**6
            assert pools.split(v, total, case.k)[0] == s
    print(f"  {pairs} ordered pairs per suffix, floor(log2 T) {T.bit_length()-1}")
    print(f"  {len(wanted)} explicit continuations passed on all 15 edges")


def count(case, link):
    n = case.n
    chunks = (n+143)//144
    assert (chunks-1) <= 47
    # Public challenge witnesses and systematic hashes with zero or shift seed.
    wanted = {(1 << (case.k-1)) + u for u in range(chunks)}
    wanted.add(1)
    for m in (4864, 3456):
        high = n-m
        assert 0 < high <= m
        wanted.add(1 | (1 << (144+high-1)))
        # Mathematical identity for arbitrary words, tested at block boundaries.
        for x in (0, (1 << n)-1, 1 << m, 1 << (n-1), (1 << m)-1):
            a = link.systematic(x, 0, n=n, m=m)
            b = link.systematic(x, 1 << (high-1), n=n, m=m)
            assert a | ((a ^ b) << m) == x
    public_suffix(case, wanted)
    # Exact counting lower bound, subtracting an upper bound on periodic strings.
    legal = sum(comb(n, j) for j in range(case.low, n-case.low+1)) - (1 << 65)
    assert legal**5 > 1 << (5*n-1)
    weight = comb(n, n//2)
    tight = ((weight-(1 << 65))**5-1).bit_length()
    assert tight == (weight**5-1).bit_length()
    print(f"  Five private words: exact {5*n} bits, fixed central weights {tight} bits")
    # At width 5*h-1, success squared <= sqrt(1/2) + beta.
    assert Q(47*2**case.b, 2**144) < Q(1, 2**126)
    assert Q(71, 100)**2 > Q(1, 2)
    assert (Q(99, 100)*(1-Q(1, 2**70)))**2 > Q(71, 100)+Q(1, 2**63)
    print(f"  With 99% conditional success and late donor ranks, at least {5*case.h} bits")
    for m in (4864, 3456):
        rank = 256+1280+5*1152+(1280 if m == 4864 else 0)
        kept = 5*(n-m)+rank
        # The projected output has equal-size unrestricted fibres at the cut.
        assert legal**5 > (1 << (5*m-rank)) * (1 << (kept-1))
        print(f"  {m//8}-byte exact-command interface: {kept} bits, saving {5*n-kept}")


def tiny(link):
    # Two links, 5 input bits per link, 3 output bits per link.
    # Require the first bit individually and the XOR of the two second bits.
    # The predicted number of classes is 2^(2*2 + 2 + 1).
    full, projected, online = set(), set(), set()
    for x, y in product(range(32), repeat=2):
        all_outputs = []
        answers = []
        for d in range(16):
            p = link.systematic(x, d, n=5, m=3)
            q = link.systematic(y, d, n=5, m=3)
            all_outputs.append((p, q))
            answers.append((p & 1, q & 1, (p ^ q) & 2))
        full.add(tuple(all_outputs))
        projected.add(tuple(answers))
        online.add(answers[0])
    assert (len(full), len(projected), len(online)) == (1024, 128, 8)
    print("PASS  All 1024 word pairs x 16 seeds, full / projected / fixed: 1024 / 128 / 8")


if __name__ == "__main__":
    for case in (bounds.SHORT, bounds.LONG):
        module, _ = setup(case)
        print(f"{case.blocks} blocks, {case.n} retained bits")
        field(module)
        count(case, module)
    tiny(module)
