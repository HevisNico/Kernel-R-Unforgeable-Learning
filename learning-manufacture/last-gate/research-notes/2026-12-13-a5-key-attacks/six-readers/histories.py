"""Finite witness experiment on one generated run. No external input.

Keep all products, every authentication tag and 16 exposed gates fixed.
Exhibit 256 independent changes of the key on equally possible private histories.
"""
from functools import reduce
from operator import xor
from random import Random

from host import ROLES, publish, rebuild, split, strip
from readers import GF, LANE, MATRIX, N, S, Reader, fields, issue, pack


def invert(matrix):
    n = len(matrix)
    a = [list(row) + [int(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for k in range(n):
        pivot = next(i for i in range(k, n) if a[i][k])
        a[k], a[pivot] = a[pivot], a[k]
        inv = GF[a[k][k]].index(1)
        a[k] = [GF[inv][v] for v in a[k]]
        for i in range(n):
            if i != k and (c := a[i][k]):
                a[i] = [v ^ GF[c][p] for v, p in zip(a[i], a[k], strict=True)]
    assert all(row[:n] == [int(i == j) for j in range(n)] for i, row in enumerate(a))
    return [row[n:] for row in a]


def dot(row, target):
    return reduce(xor, (GF[a][b] for a, b in zip(row, target, strict=True)), 0)


def test_histories():
    rng = Random(65128)
    z = bytes(rng.choices(range(60), k=N))
    f, (x, w) = split(z)
    y = publish(z)
    original = issue(z)
    private = fields(0, strip(z, 0))
    # Read all inputs on four rows per edge. Every edge touches a different
    # role-0 byte. Choose the next shift using the previous middle symbol.
    exposed = set()
    t = original.tags[0][0] % 4
    for i in range(16):
        k = 4*S + 16*i + t
        exposed.add(k)
        exposed.update(range(16*i, 16*i+4))
        j = (4*i+t) % S
        exposed.update(range(8*S+4*j, 8*S+4*j+4))
        t = z[k] % 4
    assert len(exposed) == 16*9
    # Vary only the last 68 bytes of the X block reserved for role 0.
    inverse = invert([row[16:] for row in MATRIX])
    old = pack(x[:LANE])
    for bit in range(256):
        delta = (1 << bit).to_bytes(32, "big")
        target = bytes(36) + delta
        changed = old[:16] + bytes(v ^ dot(row, target)
                                   for v, row in zip(old[16:], inverse, strict=True))
        new_x = bytearray(x)
        for i in range(64, LANE):
            dibit = (changed[i//4] >> (6 - 2*(i % 4))) & 3
            new_x[i] = (x[i] & ~3) | dibit
        zz = rebuild(f, (bytes(new_x), w))
        assert all(zz[k] == z[k] for k in exposed)
        assert split(zz)[0] == f and publish(zz) == y
        other = fields(0, strip(zz, 0))
        assert (other.point, other.mask) == (private.point, private.mask)
        assert bytes(a ^ b for a, b in zip(other.share, private.share, strict=True)) == delta
        # Reissue the entire public message on each alternative history.
        alt = issue(zz)
        assert (alt.wire, alt.tags) == (original.wire, original.tags)
        assert int.from_bytes(original.key, "big") ^ int.from_bytes(alt.key, "big") == 1 << bit
        if bit in (0, 63, 128, 255):
            for r in ROLES:
                assert Reader(r, strip(zz, r)).accept(original.wire, original.tags[r]) == alt.key
    print("256 full reissues preserved all products, the frame, 16 edge probes (144 labels)")
    print("and all six tags. Each changed exactly the prescribed bit of the result.")
    print("On four of those histories, all 24 reads gave the new keys.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    test_histories()
