"""Reproducible finite checks. No external files, packages or service needed."""
from collections import Counter
from itertools import chain, combinations
from random import Random

import host as h
import readers as sx
from histories import test_histories


def rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def gcd(a, b):
    while b:
        a, b = b, rem(a, b)
    return a


def field_test(p, d, prime_divisors):
    assert p.bit_length() == d + 1
    x = 2
    for i in range(1, d + 1):
        sq = sum(1 << (2*j) for j in range(d) if (x >> j) & 1)
        x = rem(sq, p)
        if i in {d // q for q in prime_divisors}:
            assert gcd(x ^ 2, p) == 1
    assert x == 2


def check_tables(rng):
    field_test(0x11B, 8, (2,))
    field_test(sx.MOD, 144, (2, 3))
    assert all(len(set(row)) == 256 for row in sx.GF[1:])
    assert sx.BLOCKS == 560 and sx.WIRE == 560*18
    assert 6*sx.BLOCKS < 1 << (144-132)
    assert Counter(i % 4 for i in range(60)) == {i: 15 for i in range(4)}
    # Horner evaluation and an independent power-sum calculation.
    w = rng.randbytes(sx.WIRE)
    p = sx.Fields(rng.getrandbits(144), rng.getrandbits(144), bytes(32))
    y, power = p.mask, 1
    for k in range(sx.WIRE-18, -1, -18):
        power = sx.multiply(power, p.point, sx.MOD)
        y ^= sx.multiply(int.from_bytes(w[k:k+18], "big"), power, sx.MOD)
    assert sx.tag(w, p) == y.to_bytes(18, "big")
    print("Both fields passed irreducibility checks. The 560-block tag matched the power sum.")


def check_group():
    assert len(h.PERMS) == 60 and h.PERMS[0] == tuple(range(5))
    centralizers = {}
    for g in range(1, 60):
        assert h.MUL[g][h.INV[g]] == h.MUL[h.INV[g]][g] == 0
        c = frozenset(x for x in range(60) if h.MUL[x][g] == h.MUL[g][x])
        centralizers[c] = g
    assert Counter(map(len, centralizers)) == {3: 10, 4: 5, 5: 6}
    assert all(c & d == {0} for c, d in combinations(centralizers, 2))
    # Tree labels all identity. Vary one or two off-tree products.
    for c, g in [(frozenset(range(60)), 0), *centralizers.items()]:
        p = bytearray(16)
        p[2] = g
        f = h.Frame((bytes(4),)*4, bytes(p), (bytes(4),)*4)
        y = f.products()
        assert all(len(list(h.layer_options(y, a))) == len(c) for a in range(1, 4))
        try:
            h.normalize(y)
        except ValueError:
            pass
        else:
            raise AssertionError("ambiguous public data accepted")
    p[2:4] = bytes(list(centralizers.values())[:2])
    f = f._replace(p=bytes(p))
    assert h.normalize(f.products()) == f
    impossible = bytearray(64)
    impossible[4*2+1] = 1
    assert not list(h.layer_options(bytes(impossible), 1))
    print("All 21 centralizers and all pairwise intersections checked.")
    print("Public layer multiplicities 0, 1, 3, 4, 5 and 60 reproduced.")


def check_host(s, rng):
    rows = list(h.rows(s))
    assert len(rows) == 16*s
    assert all(len(set(row)) == 3 for row in rows)
    assert Counter(chain.from_iterable(rows)) == {i: 4 for i in range(12*s)}
    assert len({tuple(sorted(pair)) for row in rows for pair in combinations(row, 2)}) == 48*s
    assert sorted(k for r in h.ROLES for k in h.positions(s, r)) == list(range(12*s))
    z = bytes(rng.choices(range(60), k=12*s))
    f, roots = h.split(z)
    y = h.publish(z)
    assert h.Frame.parse(f.wire()) == f and f.products() == y and h.normalize(y) == f
    for r in h.ROLES:
        local = h.strip(z, r)
        assert len(local) == 2*s and h.read(f, r, local) == roots
    assert h.rebuild(f, roots) == z
    x, w = roots
    for alt in ((bytes([(x[0]+1) % 60]) + x[1:], w), (x, w[1:] + w[:1])):
        zz = h.rebuild(f, alt)
        assert h.publish(zz) == y and h.split(zz) == (f, alt)
    print(f"s = {s}. Degree four, linear host, six disjoint inverses and frame verified.")
    return z


def check_protocol(z, rng):
    out = sx.issue(z)
    y = h.publish(z)
    other = sx.issue(bytes(rng.choices(range(60), k=sx.N)))
    assert other.wire != out.wire and len(out.key) == 32
    # Confirm that the six input blocks use different roots, including the
    # two strips whose direct C lane comes first.
    roots = []
    for r in h.ROLES:
        local = h.strip(z, r)
        assert sx.Reader(r, local).accept(out.wire, out.tags[r]) == out.key
        assert sx.Reader(r, local).accept_products(y, out.tags[r]) == out.key
        start = (0, 0, 1, 2, 1, 2)[r]*sx.LANE
        for pos in h.positions(sx.S, r)[start:start+sx.LANE]:
            assert pos < 4*sx.S or pos >= 8*sx.S
            roots.append(pos//4 if pos < 4*sx.S else pos//4 - sx.S)
        changed = bytes([(out.wire[0]+1) % 60]) + out.wire[1:]
        bad_tag = bytes([out.tags[r][0] ^ 1]) + out.tags[r][1:]
        cases = ((changed, out.tags[r]), (out.wire, bad_tag),
                 (out.wire[:-1], out.tags[r]), (out.wire, bad_tag[:-1]),
                 (bytes([60])+out.wire[1:], out.tags[r]), (other.wire, other.tags[r]))
        for wire, tag in cases:
            reader = sx.Reader(r, local)
            assert reader.accept(wire, tag) is None
            try:
                reader.accept(out.wire, out.tags[r])
            except RuntimeError:
                pass
            else:
                raise AssertionError("second submission accepted")
    assert sorted(roots) == list(range(2*sx.S))
    assert sx.Reader(0, h.strip(z, 0)).accept_products(bytes(16*sx.S), out.tags[0]) is None
    print("Six readers matched on both encodings and every root belongs to exactly one block.")
    print("36 negative cases and 36 retries rejected. Ambiguous product input rejected.")


def run():
    rng = Random(651213)
    check_tables(rng)
    check_group()
    for s in (4, 5, 9, 128, sx.S):
        z = check_host(s, rng)
    check_protocol(z, rng)
    test_histories()
    print("All synthetic checks passed. No claim about a physical source.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
