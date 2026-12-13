"""Reproduce the 15-link experiments. Use only a trusted PR 64 checkout."""
from hashlib import sha256
from pathlib import Path
from random import Random
import sys
import guards

if not __debug__:
    raise RuntimeError("Enable assertions")

B = 20480
N = 6400
FULL = (1 << B)-1
PIN = {
    "link.py": "cfbb80332c4e060069ea36f5874eb470eec8481e030dba4dff511ab790d6b4ee",
    "trials.py": "39290fd5139a484ebcf88a25325975ba2c79fd8f1e8fa1f0120081f3e39e6fab",
    "processes.py": "b11c8b7372b67afe263ce44ec37b27c7d1730c6e198a7f0cdd1f55cc71a30339",
}


def source(high, rand, memory):
    """Refresh to the PR marginal except for runs of copied positions."""
    tape = rand(B) & rand(B)
    if high:
        tape ^= FULL
    if memory:
        flags = FULL ^ 1
        for _ in range(memory):
            flags &= rand(B)
        while flags:
            bit = flags & -flags
            tape ^= ((tape << 1) ^ tape) & bit
            flags ^= bit
    return tape


def asymmetric(high, rand):
    return source(high, rand, 0 if high else 6)


def pinned(base):
    folder = Path(base).resolve()/"rejected-trials"
    for name, hexdigest in PIN.items():
        if sha256((folder/name).read_bytes()).hexdigest() != hexdigest:
            raise RuntimeError("Reference mismatch in " + name)
    sys.path.insert(0, str(folder))
    import link, trials, processes
    assert (link.BLOCKS, link.N, link.FULL, link.PUBLIC) == (B, N, FULL, 6543)
    return link, trials, processes


def padded(l):
    records = {e: (FULL, 0) for e in l.LINKS}
    # The next link supplies a fixed suffix ending in a one, all else zero.
    pairs = l.PUBLIC-1
    mask = (1 << (2*pairs))-1
    two = ((mask//3)*2) ^ (3 << (2*pairs-2))
    records[l.LINKS[1]] = FULL ^ mask, two
    exps = []
    for d in (0, 1):
        keep, two = FULL ^ 3, 1 if d else 2
        records[l.LINKS[0]] = keep, two
        u, seed, count = l.public_coins(records)
        assert count == l.PUBLIC and u == d and seed == 1 << (l.SEED-1)
        row = []
        for x0 in (0, 1):
            x = ((1 << (N//2))-1) << (0 if x0 else N//2)
            assert l.help_word(x, u).weight == N//2
            a, b = (x << 2) | two, (x << 2) | (3 ^ two)
            assert l.take(a, keep) == l.take(b, keep) == x
            # At stay probabilities 9/10 and 1/10 the integer weight is
            # 9^(number of A stays + number of B changes).
            changes = lambda z: ((z ^ (z >> 1)) & (FULL >> 1)).bit_count()
            row.append(B-1-changes(a)+changes(b))
        exps.append(row)
    floor = min(map(min, exps))
    assert [[9**(v-floor) for v in row] for row in exps] == [[1,81],[81,1]]
    print("PASS  Full-size witness. Both public orders and both private words pass the PR screens")


def run(base=None):
    if base:
        l, trials, _ = pinned(base)
        cells, six, _, delayed = trials.reference(base)
        padded(l)
        links = l.LINKS
    else:
        from itertools import combinations
        links = tuple(combinations(range(6), 2))
    for label, ma, mb in (("IID",0,0), ("Asymmetric",6,0), ("Matched",7,7)):
        rand = Random(12582026).getrandbits
        records, words = {}, {}
        for edge in links:
            a, b = source(False, rand, ma), source(True, rand, mb)
            keep, two = FULL ^ a ^ b, a & (FULL ^ b)
            records[edge] = (keep, two)
            assert keep.bit_count() >= N
            if base:
                sums, x, y = trials.sample_device(six.acquire_device(*edge), cells.decode, a, b)
                assert sums == records[edge] and x == y == l.take(a, keep) == l.take(b, keep)
                words[edge] = x
        c = guards.encode(records)
        value, quotient = c.split()
        assert guards.decode(c.frame, (quotient << 6543) | value) == records
        counts = [k.bit_count() for k,t in records.values()]
        print(f"{label}. Matches {min(counts)}..{max(counts)}, centres {c.centres}, "
              f"floor(log2 T) {c.total.bit_length()-1}, required 6703")
        if not base:
            continue
        point, seed, _ = guards.public_coins(records, l)
        assert (point | (seed << 144)) == value
        modes = [("guarded", point, seed)]
        if label != "Asymmetric":
            u, d, _ = l.public_coins(records)
            modes.append(("original", u, d))
        for mode, u, d in modes:
            material = {}
            for i, edge in enumerate(links):
                x = words[edge]
                y, missing = trials.fault(x, i)
                z = l.reconcile(y, missing, l.help_word(x, u), u)
                assert z == x
                raw = l.extract(z, d)
                ref = (x & ((1 << l.M)-1)) ^ delayed.toeplitz(x >> l.M, l.N-l.M, l.M, d)
                assert int.from_bytes(raw, "little") == ref
                material[edge] = six.derive(raw)
            result, rows, diag = six.agree(material)
            assert len(result) == 32 and len(six.tags(material, rows)) == 60
            assert six.add(*diag) == bytes(160)
            print(f"PASS  {label}, {mode}. 15 boundary corrections, six agree, 60 tags computed")


def fresh(base):
    # Installed separately in the coordinator and every spawned interpreter.
    l, _, processes = pinned(base)
    l.public_coins = lambda records: guards.public_coins(records, l)
    processes.draw = asymmetric
    if __name__ == "__main__":
        processes.run(str(Path(base).resolve()))


if __name__ in ("__main__", "__mp_main__"):
    if len(sys.argv) == 3 and sys.argv[2] == "--fresh":
        fresh(sys.argv[1])
    elif len(sys.argv) <= 2 and __name__ == "__main__":
        run(*sys.argv[1:])
    else:
        raise SystemExit("usage: python3 replay.py [trusted-key-between-two-lessons [--fresh]]")
