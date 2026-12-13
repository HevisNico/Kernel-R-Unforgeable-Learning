"""Finite tests using public, deterministic fixtures. No production randomness."""
import argparse
import importlib.util
import sys
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
from random import Random

from bounds import LONG, SHORT
from pools import EDGES, combine, decode, encode, pieces, pool, rank, split, unrank

if not __debug__:
    raise RuntimeError("Run without -O")


def fibres():
    # 0/2 are public rejections, 1/3 are the two private signs of a match.
    seen = {}
    for w in product(range(4), repeat=8):
        record = bytes(1 if x % 2 else x for x in w)
        code = encode(record)
        assert decode(code) == record
        frame = (code.anchors, code.counts, tuple(x for x in w if x%2))
        signature = w[0], sorted(Counter(zip(w, w[1:])).items())
        known, total, values = seen.setdefault(frame, (signature, code.total, set()))
        assert known == signature and total == code.total and code.value not in values
        values.add(code.value)
    assert all(len(v) == n for _, n, v in seen.values())
    assert any(n > 1 for _, n, _ in seen.values())
    print(f"PASS {4**8} four-symbol paths, {len(seen)} frames with private signs fixed")
    # Include repeated and distinct pairs in one nontrivial group.
    classes = {}
    for word in product(range(4), repeat=6):
        hist, i, total = rank(list(word), 4)
        assert tuple(unrank(hist, i)) == word
        classes.setdefault(hist, set()).add(i)
        assert 0 <= i < total
    assert sum(map(len, classes.values())) == 4**6
    probe = bytes([0] + [v for a in range(4) for v in (2*(a&1), a&2, 0)])
    code = encode(probe)
    assert code.total == 24
    for v in range(24):
        alt = code._replace(value=v)
        assert encode(decode(alt)) == alt
    print("PASS 4096 multiset rankings and all 24 reorderings of a two-site example")


def structure():
    for edge in EDGES:
        others = pool(edge)
        assert len(others) == 6 and len(set(others)) == 6
        assert set(others) == {e for e in EDGES if not set(e).intersection(edge)}
    for mask in product((0, 1), repeat=12):  # 0 is a rejection
        def count(s):
            return sum(c[0] for c, _ in pieces(s))
        full = count(mask)
        assert full == sum(2*(len(run)-1)//3 for run in bytes(mask).split(b'\x01') if run)
        for i in range(len(mask)):
            assert count(mask[:i])+count(mask[i:]) <= full
            if mask[i]:
                assert count(mask[:i]+(0,)+mask[i+1:]) >= full
    for total in range(8, 66):
        counts = Counter()
        for v in range(total):
            try:
                s, q = split(v, total, 3, 0)
                assert v == q*8+s
                counts[q, s] += 1
            except ValueError as exc:
                assert str(exc) == "last interval" and v >= total//8*8
        assert counts == Counter(product(range(total//8), range(8)))
    try:
        split(0, (1 << 6703)-1, 6543)
    except ValueError as exc:
        assert str(exc) == "capacity"
    else:
        raise AssertionError("small frame accepted")
    print("PASS 15 disjoint-edge pools, 4096 placement masks and complete intervals")


def dimension(rows):
    basis = {}
    for a in rows:
        while a:
            i = a.bit_length()-1
            if i not in basis:
                basis[i] = a
                break
            a ^= basis[i]
    return len(basis)


def overlap():
    # Four readers. Each edge has a uniform three-bit input and a public
    # two-bit rank. Each reader reports the XOR of three local projections.
    edges = list(combinations(range(4), 2))
    donors = [next(j for j, f in enumerate(edges) if set(f).isdisjoint(e)) for e in edges]
    stars = [[j for j, e in enumerate(edges) if i in e] for i in range(4)]
    def form(j, v):
        return (1 + 2*v) << (3*j)
    def tv(observed, target):
        exponent = dimension(observed+target)-dimension(observed)
        return 1-Q(2**exponent, 2**len(target))
    dist, one, global_bit = Q(0), Q(0), Q(0)
    for ranks in product(range(4), repeat=6):
        y = [form(i, ranks[donors[i]]) for i in range(6)]
        meters = [sum(form(j, ranks[star[(i+1)%3]]) for i, j in enumerate(star))
                  for star in stars]
        # With other words fixed only two meter terms vary.
        local = [m & 7 for m in meters[:2]]
        one += tv(local, y[:1])
        dist += tv(meters, y)
        global_bit += tv(y[:1], y)
    one, dist, global_bit = (v/4**6 for v in (one, dist, global_bit))
    assert one == Q(7, 32) and dist == Q(487, 8192) and dist <= 6*one
    assert global_bit == Q(1, 2)
    print(f"PASS 4096 public-rank vectors, four overlapping meters, TV {dist}, "
          f"one edge given others {one}, post-seed bit {global_bit}")


def tapes(blocks, get):
    # Same draw order as PR 64's asymmetric command fixture.
    full = (1 << blocks)-1
    low = get(blocks) & get(blocks)
    copy = full ^ 1
    for _ in range(6):
        copy &= get(blocks)
    while copy:
        i = copy & -copy
        low ^= ((low << 1) ^ low) & i
        copy ^= i
    high = full ^ (get(blocks) & get(blocks))
    return low, high


def old_size(record):
    # Only for comparison with the original singleton selector on six links.
    hist = Counter()
    for i in range(1, len(record)-1, 2):
        a, b, d = record[i-1:i+2]
        if 1 not in (a, b, d):
            hist[a, d, b] += 1
    return prod(comb(hist[a, d, 0]+hist[a, d, 2], hist[a, d, 2])
                for a, d in product((0, 2), repeat=2))


def reference(folder, stem, file, digest):
    path = folder / stem / file
    if sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(f"PR 64 source mismatch in {file}")
    spec = importlib.util.spec_from_file_location(file[:-3], path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def adapters(folder, c):
    link = reference(folder, "rejected-trials", "link.py",
                     "cfbb80332c4e060069ea36f5874eb470eec8481e030dba4dff511ab790d6b4ee")
    guards = reference(folder, "rejection-order", "guards.py",
                       "87cfe5876bee7133b375e44f4062ce240a2f024a53f04995df464db8dce2f1c1")
    # Test the longer shortened code in a fresh module. Do not edit the source.
    link.N, link.WMIN, link.WORD = c.n, c.low, (1 << c.n)-1
    assert link.G.bit_length() == 209 and link.evaluations(link.G) == [0]*32
    reference(folder, "reservoir-pairs", "cells.py",
              "9923aec77ca892e8ff439d77338c60b3e116cdb8e85e606254e8858000972c3d")
    six = reference(folder, "reservoir-pairs", "six.py",
                    "c167c4402cb88cf617c51cca82d28669a9886ebdfc9554732f9a8da7bf735560")
    return link, guards, six


def compact_material(six, raw):
    # Extract the four required blocks directly. No diagnostic is published.
    assert len(raw) == 432
    v = [six.linear(six.columns(j-i), raw[i:j])
         for i, j in ((0, 176), (176, 336), (336, 384), (384, 432))]
    return six.Material(v[0], v[1], b"", v[2], v[3])


def agree(six, materials):
    _, rows, lab = six.agree(materials[608])
    assert len(six.tags(materials[608], rows)) == 60 and len(lab) == 6
    compact = materials[432]
    q = six.qwords(compact)
    rows = tuple(six.add(six.local_row(i, q[i]), six.mask(i, compact, "row"))
                 for i in six.READERS)
    assert all(six.recover(i, q[i], rows) == six.add(*q) for i in six.READERS)
    assert len(six.tags(compact, rows)) == 60
    print("  Six readers agreed for both output lengths, 60 tags computed per layout")


def check_word(x, n):
    assert 0 <= x < (1 << n)
    assert all((x ^ (x>>d)) & ((1 << (n-d))-1) for d in range(1, 65))


def fixture(c, folder):
    if folder:
        link, guards, six = adapters(folder, c)
        materials = {608:{}, 432:{}}
    get = Random(12582026).getrandbits
    words, codes, old = {}, {}, {}
    for e in EDGES:
        a, b = tapes(c.blocks, get)
        ab = list(zip(*(x.to_bytes(c.blocks//8, "little") for x in (a, b))))
        record = bytearray()
        private = []
        for u, v in ab:
            for j in range(8):
                x, y = (u>>j)&1, (v>>j)&1
                record.append(1+x-y)
                if x == y:
                    private.append(x)
        assert len(private) >= c.n
        word = sum(x<<i for i, x in enumerate(private[:c.n]))
        assert c.low <= word.bit_count() <= c.n-c.low
        check_word(word, c.n)
        words[e] = word
        codes[e] = encode(record)
        assert decode(codes[e]) == record
        old[e] = old_size(record)
        if folder:
            full = (1 << c.blocks)-1
            masks = full^a^b, a & (full^b)
            assert guards.encode({e:masks}, c.blocks).total == old[e]
            if c == SHORT:
                assert link.take(a, masks[0]) == link.take(b, masks[0]) == word
    before, after = [], []
    for e in EDGES:
        donors = pool(e)
        before.append(prod(old[f] for f in donors).bit_length()-1)
        value, total = combine(codes, donors)
        after.append(total.bit_length()-1)
        bits, quotient = split(value, total, c.k)
        check_word(bits, c.k)
        assert value == (quotient << c.k) | bits
        for f in donors:
            value, digit = divmod(value, codes[f].total)
            assert digit == codes[f].value
        assert not value
        if folder:
            u, seed = bits & link.TAG, bits >> 144
            x = words[e]
            # Always touch the high end of the shortened code.
            for errors in (0, 8, 16):
                erasures = 32-2*errors
                missing = ((1<<erasures)-1) << (c.n-erasures)
                flips = ((1<<errors)-1) << (c.n-erasures-errors)
                got = link.reconcile((x^flips)&~missing, missing, link.help_word(x, u), u)
                assert got == x
            out = link.systematic(x, seed, n=c.n, m=4864)
            assert out.bit_length() <= 4864
            materials[608][e] = six.derive(out.to_bytes(608, "little"))
            smaller = link.systematic(x, seed, n=c.n, m=3456)
            materials[432][e] = compact_material(six, smaller.to_bytes(432, "little"))
            if c == SHORT:
                assert link.extract(x, seed) == out.to_bytes(608, "little")
    print(f"PASS {c.blocks} blocks, six-link capacity floors, threshold {c.k+160}")
    print(f"  Odd singletons {min(before)}..{max(before)}, "
          f"{sum(x<c.k+160 for x in before)}/15 below threshold")
    print(f"  Pairs and singletons {min(after)}..{max(after)}, all 15 passed")
    if folder:
        print("  PR 64 adapter, 45 boundary corrections and 30 projections passed")
        agree(six, materials)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--pr64", type=Path, help="trusted key-between-two-lessons folder")
    args = parser.parse_args()
    fibres()
    structure()
    overlap()
    for case in (SHORT, LONG):
        fixture(case, args.pr64)
