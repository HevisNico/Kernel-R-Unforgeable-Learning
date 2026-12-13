"""Optional cross-check against the two pinned, trusted GitHub source files."""
import hashlib
import importlib.util
from pathlib import Path
from random import Random
import sys

import host as h
import readers as sx
from pr65_control import pinned


def load_ring(path):
    digest = "ca373ccc478c29c46cb4bb81bdfd10117b5cd2e059253ddb0a8990e3c2408fce"
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError("expected interval.py from the pinned PR 64 revision")
    spec = importlib.util.spec_from_file_location("ring", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def acquire(ring, rng):
    bits = []
    accepted = []
    while len(accepted) < 2*sx.S:
        q = rng.randrange(64)
        bits.extend((q >> i) & 1 for i in range(5, -1, -1))
        if q < 60:
            accepted.append(q)
    # Pass only the ordered lessons to the simulated acquisition device.
    samples, _ = ring.observe(ring.ordered(bits), len(bits))
    ranks = [sum(b << (5-j) for j, b in enumerate(samples[i:i+6]))
             for i in range(0, len(samples), 6)]
    result = bytes(q for q in ranks if q < 60)
    assert result == bytes(accepted)
    return result, len(samples)


def compare(interval_path, group_path):
    ring = load_ring(interval_path)
    ref = pinned(group_path)
    group = ref.Group(4)
    rank = [h.INDEX[p] for p in group.perm]
    assert sorted(rank) == list(range(60))
    assert all(rank[group.MUL[x][y]] == h.MUL[rank[x]][rank[y]]
               for x in range(60) for y in range(60))
    print("All 3,600 products agree with PR 65 through the projective action.")
    rng = Random(6465)
    z = bytearray(sx.N)
    local, total = [], 0
    for r in h.ROLES:
        strip, bits = acquire(ring, rng)
        total += bits
        local.append(strip)
        for k, v in zip(h.positions(sx.S, r), strip, strict=True):
            z[k] = v
    z = bytes(z)
    print(f"PR 64 simulated six independent strips from {total:,} synthetic order bits.")
    ids = [group.of_perm[p] for p in h.PERMS]
    gz = [ids[x] for x in z]
    rows = list(h.rows(sx.S))
    y = bytes(rank[group.prod3(gz[a], gz[b], gz[c])] for a, b, c in rows)
    assert not ref.shared_pairs(rows) and y == h.publish(z)
    issuer = sx.issue(z)
    for r in h.ROLES:
        assert sx.Reader(r, local[r]).accept_products(y, issuer.tags[r]) == issuer.key
    print("All 16,128 products matched. Each strip with products and its own tag gave the same key.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    compare(Path(sys.argv[1]), Path(sys.argv[2]))
