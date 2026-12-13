"""Public waveform records for a finite joint-observation replay.

By default the small enumeration runs offline. Pass the repository root
with the four reference files at 1375cd7 to replay all 256 changes. No real key is used.
"""
from collections import Counter
import hashlib
from itertools import product, combinations
from pathlib import Path
from random import Random
import sys
from native import (receiver, public_stage, gate, outer, decode, n,
                    calibrate, require, TOL, deficit, exp)


def tables_for_pair(i, j, exact=False):
    """The two flags enter separately. The public sum is read only after both cells."""
    sign = lambda k: 1 if k%2 else -1
    x,y,z = sign(i),sign(j),sign(i+j)
    p = outer(x,y,-x,z,-y)
    q = outer(y,-x,-y,-z,x)
    G = gate(z,-x,y)
    left,right = calibrate(p,q) if exact else ((n(".15"),n(".59")),(n(".28"),n(".63")))
    table, losses = {}, {}
    for a,b in product((0,1), repeat=2):
        f,w = receiver(p,q,left[a],right[b])
        pulse_times,v = public_stage(G,f)
        table[a,b] = pulse_times
        losses[a,b] = (deficit(w,n(12),n(0)), deficit(v,n(12),n(0)))
        require(decode(pulse_times)==a+b, "sum")
    require(table[0,1] == table[1,0] and len(set(table.values()))==3, "full public trace")
    if exact:
        require(all(abs(a-b)<TOL for a,b in zip(losses[0,1], losses[1,0])), "reserve")
    return table,losses


def standalone():
    m = 7
    tables = [tables_for_pair(0,1,flag)[0] for flag in (False,True)]
    for table in tables:
        public = {p:k for k,p in enumerate(sorted(set(table.values())))}
        views = {}
        for seq in product(tuple(table), repeat=m):
            view = tuple(public[table[ab]] for ab in seq)
            left,right = [],[]
            for a,b in seq:
                c = decode(table[a,b])
                if c == 1:
                    left.append(a)
                    right.append(1-b)
            require(left == right, "split agreement")
            views.setdefault(view, Counter())[tuple(left)] += 1
        require(len(views)==3**m, "number of waveform records")
        for v,fibre in views.items():
            require(len(fibre) == 2**v.count(public[table[0,1]]) and set(fibre.values())=={1},
                    "uniform fibre")
    print("PASS  Both modes, 16384 input pairs and 2187 waveform records per mode")


def reuse():
    rng = Random(651606)
    k = exp(-120)
    count = 0
    worst = n(0)
    for i,j in combinations(range(6),2):
        x,y = rng.getrandbits(9600),rng.getrandbits(9600)
        count += (x^y).bit_count()
        for exact in (False,True):
            table,loss = tables_for_pair(i,j,exact)
            # Apply the pre-integrated affine slot maps to two histories.
            # The histories exchange every split and keep every tie.
            states = [n(33),n(11),n(33),n(11)]
            for slot in range(9600):
                a,b = (x>>slot)&1,(y>>slot)&1
                require(table[a,b]==table[b,a], "waveform swap")
                for t,z in enumerate(loss[a,b]+loss[b,a]):
                    states[t] = k*states[t]+z
                require(max(states) < n(2)**-92, "bin")
                if exact:
                    worst = max(worst,abs(states[0]-states[2]),abs(states[1]-states[3]))
    require(worst<TOL, "exact slot accumulation")
    print("PASS  15 pairs of reused cells and 144000 slots per mode")
    print("Complemented split positions =",count)
    print("Largest calibrated deficit difference at 12-unit slot ends =",str(float(worst)))


HASHES = {
    "interval.py": "ca373ccc478c29c46cb4bb81bdfd10117b5cd2e059253ddb0a8990e3c2408fce",
    "moments.py": "7b1fc9fe7dd4a81ae2803546fd4c6656526970f44f23fa56df54c517c797eaf6",
    "without-issuer/model.py": "59f6c4ae990eafe672b2e6b90e3eb13785894f44de238d2c0d6bbd59e07dd212",
    "without-issuer/check.py": "5aa668d73b032494c42e847d0a42ee91ed95356316b8c773b0174a107a014b7d",
}


def lift(repo):
    root = Path(repo).resolve() / "learning-manufacture/key-between-two-lessons"
    for filename, digest in HASHES.items():
        content = (root / filename).read_bytes()
        require(hashlib.sha256(content).hexdigest() == digest, "source mismatch " + filename)
    sys.path.insert(0, str(root / "without-issuer"))
    import check as ref
    import model as m
    print("Verified four source hashes from PR 64 commit 1375cd7.")
    require(__debug__, "run without -O")
    rng = Random(651606)
    pairs = {e: (rng.getrandbits(9600), rng.getrandbits(9600)) for e in m.LINKS}
    q = [rng.randbytes(32) for i in m.NODES]
    secret = m.add(*q)
    tables = {e: tables_for_pair(*e)[0] for e in m.LINKS}
    full = (1 << 9600)-1

    def stream(e, a, b):
        # Each actual ordered pair of FIRE dates identifies a whole waveform.
        # Pack positions by that real-valued pair before decoding the pulses.
        records = {p:0 for p in set(tables[e].values())}
        for (u,v), out in tables[e].items():
            records[out] |= (a if u else a^full) & (b if v else b^full)
        complete = tuple(sorted(records.items()))
        bits = [0]*3
        for out,mask in complete:
            bits[decode(out)] |= mask
        require(bits[0]|bits[1]|bits[2] == full, "complete waveform log")
        view = (bits[1]|bits[2],bits[2],complete)
        retained = []
        active = bits[1]
        for _ in range(m.BITS):
            low = active & -active
            require(bool(low), "enough splits")
            retained.append(int(bool(a & low)))
            require(bool(a & low) != bool(b & low), "opposite flags")
            active ^= low
        return view, m.pack(retained)

    traces = {e: stream(e, *pair) for e, pair in pairs.items()}
    for e, pair in pairs.items():
        # Check the whole vectorized interface against PR 64's own sampler,
        # packer, writer and two readers before changing any histories.
        counts, raw = ref.stream(*pair)
        v, z = traces[e]
        mask = (1 << m.N)-1
        require(raw == z, "same raw word as reference")
        for k, counter in enumerate(counts):
            u, w = [(value >> (k*m.N)) & mask for value in v[:2]]
            require(counter == m.counter_word(u)+m.counter_word(w), "same count as reference")
    keys = {e: m.derive(t[1]) for e, t in traces.items()}
    wire, diag = ref.board(q, keys), ref.diagnostic(secret, keys)
    tags = ref.tags(wire, keys)
    require(len(tags) == 60 and m.add(*diag) == bytes(160), "base view")
    require(all(m.recover(i, q[i], wire) == secret for i in m.NODES), "base agreement")
    print("PASS  Two-cell readout reproduces 144000 acquisition sums and 15 raw words in PR 64")
    leaves = [0, 2, 3, 4, 5]
    star = [m.edge(i, 1) for i in leaves]
    # Collect every distinct 160-byte request before solving all at once.
    cases, requests = [], {bytes(160): None}
    for bit in range(256):
        delta = (1 << bit).to_bytes(32, "big")
        altq = [m.add(q[i], delta.translate(m.GF[3 if i == 0 else 2])) for i in m.NODES]
        target = m.add(secret, delta)
        need = {}
        for i, e in zip(leaves, star, strict=True):
            links = ref.local(keys, i)
            left = m.add(m.row(i, altq[i], links), wire[160*i:160*(i+1)])
            right = m.add(m.lab_row(i, target, links), diag[i])
            requests[left] = requests[right] = None
            need[e] = left, right
        cases.append((altq, target, need))
    solved = dict(zip(requests, ref.solve_block(list(requests)), strict=True))
    print("Solved", len(solved), "distinct constrained moment systems in one batch.")
    moved = []
    for altq, target, need in cases:
        alt, changes = keys.copy(), 0
        for e, (left, right) in need.items():
            diff = solved[left] + bytes(160) + solved[right]
            require(not any(diff[:16] + diff[176:192] + diff[336:352]), "frozen exposures")
            x, y = ref.move(*pairs[e], diff)
            pub, raw = stream(e, x, y)
            require(pub == traces[e][0], "entire public waveform sequence")
            require(m.add(raw, traces[e][1]) == diff, "lift to native choices")
            changes += (x ^ pairs[e][0]).bit_count()
            alt[e] = m.derive(raw)
        moved.append(changes)
        require(all(alt[0, j] == keys[0, j] for j in range(2, 6)), "full disclosures")
        require(m.add(*altq) == target and target != secret, "changed result")
        newboard = ref.board(altq, alt)
        require(newboard == wire and ref.diagnostic(target, alt) == diag, "board and diagnostic")
        require(all(m.recover(i, altq[i], newboard) == target for i in m.NODES), "six recoveries")
        require(ref.tags(newboard, alt) == tags, "all 60 tags")
    print("PASS  256 of 256 single-bit changes lifted to raw branch choices")
    print("Changed split positions per lift, minimum and maximum =", min(moved), max(moved))
    print("PASS  Same 144000 analog outputs, 6 rows, 60 tags, 6 diagnostic rows and frozen disclosures")
    print("PASS  Six recoveries per alternative, using precomputed native profiles.")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python bridge.py [companion-repository-root]")
    standalone()
    reuse()
    if len(sys.argv) == 2:
        lift(sys.argv[1])
