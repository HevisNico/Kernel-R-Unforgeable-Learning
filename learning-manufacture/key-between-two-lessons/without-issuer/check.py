"""Finite checks for the public view and the exact boundary of the model."""
from collections import Counter
from itertools import product
from random import Random

from model import (BITS, GF, INV2, LINKS, N, NODES, T, add, collect, counter_word,
                   derive, edge, interval, lab_row, moments, observe, pack, recover, row, tag)


def trajectory(v, n):
    # The normal sampler deliberately omits individual midpoint states from
    # diagnostics. Use its attempt rule to audit sums of the two states here.
    bits = [(v >> i) & 1 for i in range(n)]
    ref, gated, trace = set(), set(), []
    for slot, lesson in enumerate(interval.ordered(bits)):
        wr = interval.attempt(ref, lesson)
        wg = interval.attempt(gated, lesson) if slot else None
        trace.append((sum(1 << i for i in ref), wr, wg, sum(1 << i for i in gated)))
    return observe(v, n), trace


def check_m2():
    count = 0
    for n in range(2, 6):
        traces = [trajectory(v, n) for v in range(1 << n)]
        assert all(i == s for i, (s, _) in enumerate(traces))
        views, fibres = {}, Counter()
        for (x, a), (y, b) in product(traces, repeat=2):
            z = counter_word(x, n) + counter_word(y, n)
            # OR and AND encode the full vector of arithmetic sums per port.
            view = tuple((u[:3], v[:3], None if i % 4 == 1 else (u[3], v[3]),
                          u[3] | v[3], u[3] & v[3])
                         for i, (u, v) in enumerate(zip(a, b, strict=True)))
            assert views.setdefault(z, view) == view
            secret = collect(x, z, False, n)
            assert secret == collect(y, z, True, n)
            fibres[z, tuple(secret)] += 1
            count += 1
        assert len(views) == 3**n and set(fibres.values()) == {1}
        for z in views:
            k = sum((z >> (2*i)) & 3 == 1 for i in range(n))
            assert sum(zz == z for zz, _ in fibres) == 1 << k
    print(f"{count:,} input pairs. Full aggregate trajectories and retained words checked.")


def reduce_bits(basis, x):
    for k in range(5, -1, -1):
        if (x >> k) & 1 and basis[k]:
            x ^= basis[k]
    return x


def classify():
    # Per coordinate of the five-word vector, encode each coefficient bit at
    # the six nodes. Incidence matrices are binary even over GF(2^8).
    targets = set()
    for j in range(1, 6):
        d = [GF[3 if i == 0 else 2][3 if i == j else 2] for i in NODES]
        for b in range(8):
            targets.add(sum(((v >> b) & 1) << i for i, v in enumerate(d)))
    counts = Counter()
    two_step = 0
    for mask in range(1 << len(LINKS)):
        adjacency = [1 << i for i in NODES]
        basis = [0]*6
        for bit, (i, j) in enumerate(LINKS):
            if (mask >> bit) & 1:          # exposed
                continue
            adjacency[i] |= 1 << j
            adjacency[j] |= 1 << i
            v = reduce_bits(basis, (1 << i) | (1 << j))
            if v:
                basis[v.bit_length()-1] = v

        def expand(current):
            for i in NODES:
                if current & (1 << i):
                    current |= adjacency[i]
            return current

        seen = 1
        for _ in range(5):
            seen = expand(seen)
        connected = seen == 63
        # A separate linear feasibility test. Can the hidden masks offset
        # the change produced by one unit of the key on the six rows?
        private = all(reduce_bits(basis, t) == 0 for t in targets)
        assert private == connected
        exposed = mask.bit_count()
        counts[exposed, private] += 1
        if exposed <= 4:
            assert private
            for i, j in LINKS:
                # A direct path or a common neighbour via two clean edges.
                assert adjacency[i] & adjacency[j]
            two_step += 1
    yes = sum(v for (_, ok), v in counts.items() if ok)
    assert yes == 26704 and counts[5, False] == 6 and two_step == 1941
    print(f"All 32,768 exposure patterns. {yes:,} connected and {32768-yes:,} disconnected.")
    print("Every pattern with at most four exposed links has paths of length at most two.")
    print("Exactly six five-link patterns disconnect the graph.")


def solve_block(needed):
    """Solve independent moment corrections while freezing 16 leading bytes."""
    n = 160
    rows = moments.matrix(range(17, 177), n)
    matrix = [list(r)+[rhs[i] for rhs in needed] for i, r in enumerate(rows)]
    for k in range(n):
        pivot = next(i for i in range(k, n) if matrix[i][k])
        matrix[pivot], matrix[k] = matrix[k], matrix[pivot]
        inv = moments.INV[matrix[k][k]]
        matrix[k] = [GF[inv][q] for q in matrix[k]]
        for i in range(n):
            if i != k and (x := matrix[i][k]):
                matrix[i] = [a ^ GF[x][b] for a, b in zip(matrix[i], matrix[k], strict=True)]
    return [bytes(16)+bytes(line[n+j] for line in matrix) for j in range(len(needed))]


def stream(a, b):
    public, splits = [], []
    for i in range(0, 9600, N):
        x = observe((a >> i) & ((1 << N)-1))
        y = observe((b >> i) & ((1 << N)-1))
        z = counter_word(x) + counter_word(y)
        public.append(z)
        word = collect(x, z, False)
        assert word == collect(y, z, True)
        splits.extend(word)
    return public, pack(splits)


def move(a, b, diff):
    # Flip both choices on selected splits, preserving the aggregate counts.
    active = a ^ b
    change = 0
    for k in range(BITS):
        low = active & -active
        assert low
        if (diff[k//8] >> (7-k % 8)) & 1:
            change |= low
        active ^= low
    return a ^ change, b ^ change


def local(keys, i):
    return {j: keys[edge(i, j)] for j in NODES if j != i}


def board(q, keys):
    return b"".join(row(i, q[i], local(keys, i)) for i in NODES)


def diagnostic(key, keys):
    return tuple(lab_row(i, key, local(keys, i)) for i in NODES)


def tags(wire, keys):
    return tuple(tag(keys[edge(i, j)], i, j, phase,
                     wire[160*i:160*(i+1)] if phase == 1 else wire)
                 for phase in (1, 2) for i in NODES for j in NODES if i != j)


def check_histories():
    rng = Random(651606)
    pairs = {e: (rng.getrandbits(9600), rng.getrandbits(9600)) for e in LINKS}
    traces = {e: stream(*p) for e, p in pairs.items()}
    keys = {e: derive(t[1]) for e, t in traces.items()}
    q = [rng.randbytes(32) for i in NODES]
    secret = add(*q)
    wire = board(q, keys)
    authentic = tags(wire, keys)
    check = diagnostic(secret, keys)
    assert add(*check) == bytes(160)
    assert all(recover(i, q[i], wire) == secret for i in NODES)
    # Negative control. Exposing every edge of a one-node cut discloses Q0.
    isolated = add(wire[:160], *(keys[0, j].row for j in range(1, 6)))
    q0 = isolated[:32].translate(GF[INV2])
    assert q0 == q[0] and recover(0, q0, wire) == secret
    print("Five incident pad disclosures determined the key in the negative control.")

    # Four exposed edges at node 0. The remaining star centred on 1 is hidden.
    leaves = [0, 2, 3, 4, 5]
    star = [edge(i, 1) for i in leaves]
    for bit in range(256):
        delta = (1 << bit).to_bytes(32, "big")
        altq = [add(q[i], delta.translate(GF[3 if i == 0 else 2])) for i in NODES]
        newkey = add(secret, delta)
        alt = keys.copy()
        for i, e in zip(leaves, star, strict=True):
            links = local(keys, i)
            d = add(row(i, altq[i], links), wire[160*i:160*(i+1)])
            h = add(lab_row(i, newkey, links), check[i])
            alt[e] = alt[e]._replace(row=add(alt[e].row, d), lab=add(alt[e].lab, h))
        assert board(altq, alt) == wire and diagnostic(newkey, alt) == check
        assert all(alt[e].auth == keys[e].auth for e in LINKS)
        assert all(alt[0, j] == keys[0, j] for j in range(2, 6))
        assert all(recover(i, altq[i], wire) == newkey for i in NODES)
    print("All 256 basis changes preserved six public rows, tag inputs and masked comparisons.")

    # Lift the last change from pad coordinates to concrete private contact traces.
    need = [add(getattr(alt[e], field), getattr(keys[e], field))
            for field in ("row", "lab") for e in star]
    changes = solve_block(need)
    for k, e in enumerate(star):
        diff = changes[k] + bytes(160) + changes[k+5]
        assert not any(diff[:16] + diff[176:192] + diff[336:352])
        new_public, new_raw = stream(*move(*pairs[e], diff))
        assert traces[e][0] == new_public
        assert add(new_raw, traces[e][1]) == diff
        assert derive(new_raw) == alt[e]
    assert tags(wire, alt) == authentic
    print("One full lift preserved every summed contact, the selected 16 bytes per block,")
    print("all 60 tags, and all four completely disclosed links.")
    changed = bytes([wire[0] ^ 1])+wire[1:]
    newtags = tags(changed, keys)
    assert sum(a != b for a, b in zip(authentic, newtags, strict=True)) == 35
    print("A changed first row invalidated its five direct and all 30 board tags.")


def field_check():
    def mod(a, b):
        while a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length()-b.bit_length())
        return a

    for p, d, factors in ((0x11B, 8, (2,)), (T, 144, (2, 3))):
        x = 2
        for i in range(1, d+1):
            x = mod(sum(1 << (2*j) for j in range(d) if (x >> j) & 1), p)
            if i in {d//q for q in factors}:
                a, b = p, x ^ 2
                while b:
                    a, b = b, mod(a, b)
                assert a == 1
        assert x == 2
    print("Irreducibility checks passed in both fields.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    field_check()
    check_m2()
    classify()
    check_histories()
