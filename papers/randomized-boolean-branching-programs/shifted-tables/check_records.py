"""Finite checks for What a table of failed runs can tell us.

Use Python 3.10+ without -O. These small cases test the steps separately.
The probability amplification and asymptotic time bounds are paper arguments.
"""
from collections import defaultdict
from itertools import combinations, product
from math import comb
from random import Random


def bits(x, n):
    return [(x >> i) & 1 for i in range(n)]


def pack(row):
    return sum(v << i for i, v in enumerate(row))


def xor(values):
    out = 0
    for v in values:
        out ^= v
    return out


def subsets(n, t):
    for j in range(1, t+1):
        yield from combinations(range(n), j)


def basis(rows):
    pivots = {}
    for value in rows:
        while value:
            i = value.bit_length()-1
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    return tuple(pivots.values())


def span(rows):
    out = [0]
    for v in basis(rows):
        out.extend([v ^ a for a in out])
    return out


def ball(n, radius):
    return [0]+[sum(1 << i for i in p) for p in subsets(n, radius)]


def apply(rule, values):
    op, *p = rule
    args = [values[i] for i in p]
    if op == "not":
        return 1-args[0]
    if op == "xor":
        return xor(args)
    assert op == "and" and p[0] != p[1]
    return args[0] & args[1]


def example(zero):
    # Three guard bits, three data inputs, three independent overrides.
    gates = [("and", 0, 1), ("and", 9, 2), ("not", 10)]
    for i, rule in enumerate([("and", 3, 4), ("xor", 14, 5),
                              ("and", 17, 3) if not zero else ("xor", 3, 4)]):
        j = 9+len(gates)
        gates.extend([rule, ("and", 10, 6+i), ("xor", j, j+1)])
    if zero:
        # Under a disabled override the final logical result cancels itself.
        gates.extend([("xor", 3, 4), ("xor", 20, 21)])
    gates.append(("and", 11, 9+len(gates)-1))
    return gates


def run(gates, b, u, v):
    row = bits(b, 3)+bits(u, 3)+bits(v, 3)
    for rule in gates:
        row.append(apply(rule, row))
    return row


def lifted(gates, plain, masks, k=4):
    # A recorded coordinate is an elementary input or an elementary gate.
    fresh = iter(masks)
    record, groups = [], []
    for x in plain[:9]:
        shares = [next(fresh) for _ in range(k-1)]
        shares.append(x ^ xor(shares))
        groups.append(shares)
        record.extend(shares)
    for rule, correct in zip(gates, plain[9:]):
        op, *parents = rule
        left = groups[parents[0]]
        if op == "and":
            terms = [a & b for a in left for b in groups[parents[1]]]
            record.extend(terms)
        elif op == "xor":
            terms = left+groups[parents[1]]
        else:
            assert op == "not"
            terms = [1]+left
            record.append(1)
        columns = [0]*k
        for term in terms:
            z = [next(fresh) for _ in range(k-1)]
            record.extend(z)
            for x in z:
                term ^= x
                record.append(term)
            for j, x in enumerate(z+[term]):
                columns[j] ^= x
                record.append(columns[j])
        assert xor(columns) == correct
        groups.append(columns)
    return pack([1]+record)


def check_span():
    rng = Random(109)
    checked = 0
    gaps = []
    for zero in (True, False):
        gates = example(zero)
        failed = []
        for v in ball(6, 2):
            u, y = v & 7, v >> 3
            # Compute the required overrides in topological order.
            prog = bits(7, 3)+bits(u, 3)+bits(0, 3)
            for rule in gates[:3]:
                prog.append(apply(rule, prog))
            for i in range(3):
                w = apply(gates[3+3*i], prog)
                target = (y >> i) & 1
                prog[6+i] = target ^ w
                prog.extend([w, target ^ w, target])
            failed.append(run(gates, 7, u, pack(prog[6:9])))
        for first in range(3):
            for value in ball(2-first+3, 1):
                b = (1 << first)-1 | ((value >> 3) << (first+1))
                failed.append(run(gates, b, 0, value & 7))
        assert not any(row[-1] for row in failed)
        all_rows = [run(gates, *params) for params in product(range(8), repeat=3)]
        base = basis(pack([1]+row) for row in failed)
        assert len(basis(base+tuple(pack([1]+row[:-1]+[0]) for row in all_rows))) == len(base)
        gap = len(basis(pack([1]+row) for row in all_rows))-len(base)
        assert gap == int(not zero)
        gaps.append(gap)
        corrections = set()
        for _ in range(3):
            mask = bits(rng.getrandbits(1400), 1400)
            images = {tuple(row): lifted(gates, row, mask) for row in all_rows}
            training = basis(images[tuple(r)] for r in failed)
            assert len(basis(images.values()))-len(training) == gap
            for b, u, v in product(range(7), range(8), range(8)):
                def at(*pos):
                    return images[tuple(run(gates, *pos))]
                delta = at(b, u, v) ^ at(7, u, 0) ^ at(7, 0, 0) ^ at(b, 0, v)
                if run(gates, b, u, v)[-1]:
                    assert delta
                    corrections.add(delta)
                else:
                    assert not delta
                checked += 1
        assert len(corrections) == gap
        # The third difference with respect to the entire mask vanishes.
        for _ in range(8):
            offsets = [rng.getrandbits(1400) for _ in range(3)]
            initial = rng.getrandbits(1400)
            row = rng.choice(all_rows)
            assert not xor(lifted(gates, row, bits(initial ^ v, 1400)) for v in span(offsets))
    print(f"Span: gaps {gaps}, {checked} lifted identities, one fixed correction on accepting runs")


def check_and():
    # Every wire of a single shared AND is a function of its eight parent
    # bits XOR a linear form in 48 new mask bits. Summing a Walsh character
    # over those masks is exact, with no sampling of the 2**48 assignments.
    parent = [sum(((x >> i) & 1) << x for x in range(256)) for i in range(8)]
    classes = [sum(1 << x for x in range(256)
                   if (x & 15).bit_count() % 2 == a and (x >> 4).bit_count() % 2 == b)
               for a, b in product(range(2), repeat=2)]
    wires = [(0, p) for p in parent]
    columns = [(0, 0)]*4
    idx = 0
    for a, b in product(parent[:4], parent[4:]):
        term = (0, a & b)
        wires.append(term)
        row = []
        for _ in range(3):
            row.append((1 << idx, 0))
            wires.append(row[-1])
            term = (term[0] ^ (1 << idx), term[1])
            wires.append(term)
            idx += 1
        row.append(term)
        for j, (m, f) in enumerate(row):
            old = columns[j]
            columns[j] = old[0] ^ m, old[1] ^ f
            wires.append(columns[j])
    assert idx == 48 and xor(m for m, f in columns) == 0
    assert xor(f for m, f in columns) == classes[-1]
    cnt = surviving = 0
    for sub in subsets(len(wires), 3):
        m = v = 0
        for i in sub:
            m ^= wires[i][0]
            v ^= wires[i][1]
        if not m:
            surviving += 1
            assert len({(c & v).bit_count() for c in classes}) == 1
        cnt += 1
    assert cnt == sum(comb(len(wires), r) for r in (1, 2, 3))
    print(f"Shared AND: {cnt} characters through order three, {surviving} with zero mask")


def check_cosets():
    n = 14
    required = [(i, (i+1) % n) for i in range(n)]
    unions = {tuple(sorted(set().union(*(required[i] for i in sub))))
              for sub in subsets(n, 3)}
    forms = {sum(1 << i for i in sub)
             for indices in unions for r in range(1, len(indices)+1)
             for sub in combinations(indices, r)}
    start = len(forms)
    choices = []
    while forms:
        v = 0
        for i in range(n):
            done = [p for p in forms if p.bit_length() == i+1]
            if 2*sum((v & p).bit_count() % 2 for p in done) < len(done):
                v |= 1 << i
        rem = {p for p in forms if (v & p).bit_count() % 2 == 0}
        assert 2*len(rem) <= len(forms)
        forms = rem
        choices.append(v)
    space = span(choices)
    assert len(space) <= 2*start
    for indices in unions:
        rows = [sum(((v >> i) & 1) << j for j, i in enumerate(indices)) for v in choices]
        assert len(basis(rows)) == len(indices)
    cosets = {min(x ^ u for u in space) for x in ball(n, 2)}
    sample = {x ^ u for x in cosets for u in space}
    assert len(sample) == len(space)*len(cosets)
    assert set(ball(n, 2)) <= sample
    print(f"Mask space: {start} forms, {len(unions)} required projections, "
          f"{len(cosets)} disjoint cosets of size {len(space)}")


def check_replay():
    # A small balanced example. The last bits of four disjoint groups
    # are individually fair, so the parity is invisible on all triples.
    gates = []
    for i in range(4):
        gates.extend([("and", 3*i, 3*i+1), ("xor", 12+2*i, 3*i+2)])
    population, failed = [], []
    for x in range(1 << 12):
        row = bits(x, 12)
        for g in gates:
            row.append(apply(g, row))
        population.append(row)
        if xor(row[13::2]) == 0:
            failed.append(row)
    assert len(failed)*2 == len(population)
    n = len(population[0])
    assert len(basis(pack([1]+r) for r in population)) == 1+len(
        basis(pack([1]+r) for r in failed))
    count = 0
    for indices in subsets(n, 3):
        def character(rows):
            return sum(sum(row[i] for i in indices) % 2 for row in rows)
        assert character(population) == 2*character(failed)
        count += 1
    # Find a program using only the table and input positions.
    columns = [sum(r[i] << j for j, r in enumerate(failed)) for i in range(n)]
    ones = (1 << len(failed))-1
    known, decoded = list(range(12)), {}
    while len(known) < n:
        found = False
        for i in reversed(range(12, n)):
            if i in known:
                continue
            for a, b in combinations(known, 2):
                U, V = columns[a], columns[b]
                parts = (ones ^ (U | V), V & ~U, U & ~V, U & V)
                if all(columns[i] & p in (0, p) for p in parts):
                    decoded[i] = a, b, [int(bool(columns[i] & p)) for p in parts]
                    known.append(i)
                    found = True
                    break
            if found:
                break
        assert found
    for row in population:
        played = row[:12]+[None]*(n-12)
        for i, (a, b, table) in decoded.items():
            played[i] = table[2*played[a]+played[b]]
        assert row == played
    print(f"Replay: {len(failed)} rejected rows, {count} matching characters, "
          f"{len(population)} exact replays from triples")


def check_pairs():
    # All restrictions of every binary rule to any nonempty parent domain.
    tested = 0
    for truth in range(16):
        for domain in range(1, 16):
            legal = [(i >> 1, i & 1, truth >> i & 1) for i in range(4) if (domain >> i) & 1]
            forbidden = [(i >> 1, i & 1, 1-(truth >> i & 1)) for i in range(4)]
            def extend(row):
                return row+tuple(next(i for i in range(3) if row[i] != ban[i]) for ban in forbidden)
            full = list(map(extend, legal))
            for x, y, z in legal:
                known = {0: x, 1: y}
                for j in [3, 4, 5, 6, 2]:
                    vals = {row[j] for row in full}
                    for i, val in known.items():
                        vals &= {row[j] for row in full if row[i] == val}
                    assert len(vals) == 1
                    known[j] = vals.pop()
                assert tuple(known[i] for i in range(7)) == extend((x, y, z))
                tested += 1
    # Check the pair-flip proof for every nonempty table of four bits.
    words = [bits(x, 4) for x in range(16)]
    proj = [[1 << (2*r[i]+r[j]) for r in words] for i, j in combinations(range(4), 2)]
    for mask in range(1, 1 << 16):
        allowed = (1 << 16)-1
        for row in proj:
            seen = 0
            for j, bit in enumerate(row):
                if mask >> j & 1:
                    seen |= bit
            allowed &= sum(1 << j for j, bit in enumerate(row) if bit & seen)
        data = [j for j in range(16) if allowed >> j & 1]
        cols = [sum(((v >> i) & 1) << r for r, v in enumerate(data)) for i in range(4)]
        all_rows = (1 << len(data))-1
        groups = defaultdict(int)
        for i, c in enumerate(cols):
            if c not in (0, all_rows):
                groups[min(c, c ^ all_rows)] |= 1 << i
        assert len(basis(v ^ data[0] for v in data)) == len(groups)
        for flip in groups.values():
            assert any(v ^ flip in data for v in data)
    print(f"Pairs: {tested} ternary propagations and 65535 binary tables")


def check_edits():
    # The fresh pair shares form consecutive blocks, each of even size.
    def odd_blocks(x, width, count):
        mask = (1 << width)-1
        return sum(((x >> (j*width)) & mask).bit_count() % 2 << j
                   for j in range(count))

    def edit(x, y, lo, hi, rule):
        interval = (1 << hi)-(1 << lo)
        a, b, c = bits(rule, 3)
        return (x & ~interval) | ((a*x ^ b*y ^ -c) & interval)

    # Exhaust every affine interval operation on two small blocks.
    count = 0
    for x, y in product(range(16), repeat=2):
        inherited = odd_blocks(x, 2, 2) | odd_blocks(y, 2, 2)
        for lo, hi in combinations(range(5), 2):
            cuts = sum(1 << j for j in range(2) if 2*j+1 in (lo, hi))
            for rule in range(8):
                out = edit(x, y, lo, hi, rule)
                assert not odd_blocks(out, 2, 2) & ~(inherited | cuts)
                count += 1

    # Randomly reuse prior edits at the actual block width for t=3.
    rng = Random(10917)
    H, width = 192, 8
    n = H*width
    assert sum(comb(H, j) for j in range(H//4+1)) <= 1 << (H-H//8)
    trials = 0
    for trial in range(256):
        pool = [0, (1 << n)-1]
        for _ in range(16):
            raw = rng.getrandbits(n)
            target = sum(1 << j for j in rng.sample(range(H), 2))
            delta = odd_blocks(raw, width, H) ^ target
            raw ^= sum(1 << (j*width) for j in range(H) if delta >> j & 1)
            assert odd_blocks(raw, width, H) == target
            pool.append(raw)
        for r in range(1, H//24+1):
            x = pool[-1] if r % 2 == 0 else rng.choice(pool)
            y = rng.choice(pool)
            lo, hi = sorted(rng.sample(range(n+1), 2))
            out = edit(x, y, lo, hi, (trial+r) % 8)
            pool.append(out)
            assert odd_blocks(out, width, H).bit_count() <= 6*r <= H//4
            trials += 1
    print(f"Edits: {count} affine interval operations, {trials} steps with tape reuse")


def check_live():
    rng = Random(702)
    n = 10
    size = 1 << n
    universe = (1 << size)-1
    inputs = [sum(((x >> i) & 1) << x for x in range(size)) for i in range(n)]
    total = hits = 0
    for _ in range(12):
        # The learner sees the order and the actual bit at planned positions.
        target = inputs[:]
        model = inputs[:]
        fresh = universe
        for depth in range(5):
            def rules(columns):
                values = set()
                for a, b in combinations(columns, 2):
                    parts = (universe ^ (a | b), a & ~b, b & ~a, a & b)
                    values.update(span(parts))
                return sorted(values)
            hidden = rng.choice(rules(target))
            target.append(hidden)
            candidates = rules(model)
            plan = 0
            while True:
                heads = {}
                for rule in candidates:
                    key = rule & plan
                    other = heads.setdefault(key, rule)
                    split = (other ^ rule) & fresh
                    if split:
                        probe = split & -split
                        plan |= probe
                        fresh ^= probe
                        break
                else:
                    break
            assert plan.bit_count() < len(candidates)
            # Reveal this gate only where it was requested, after planning.
            feedback = hidden & plan
            chosen = next(rule for rule in candidates if rule & plan == feedback)
            model.append(chosen)
            assert not (chosen ^ hidden) & fresh
            total += plan.bit_count()
        assert fresh.bit_count() > size//2
        if target[-1].bit_count() >= size//2:
            witness = model[-1] & fresh
            assert witness and (witness & -witness) & target[-1]
            hits += 1
    assert hits
    print(f"Live learning: {total} fresh one-bit probes, 60 batches, {hits} dense cases hit")


def check_disabled():
    trials = 0
    for truth in range(16):
        c, f, g, h = bits(truth, 4)
        for x, y, enable in product(range(2), repeat=3):
            a, b = enable & x, enable & y
            log = [a, b, a & b, enable*c, a*(c ^ f), b*(c ^ g), (a & b)*(c ^ f ^ g ^ h)]
            for i in range(4, 7):
                log.append(log[3] ^ log[4] if i == 4 else log[-1] ^ log[i])
            assert log[-1] == (enable & (truth >> (x+2*y)))
            if not enable:
                assert not any(log)
            trials += 1
    print(f"Disabled blocks: {trials} full gate traces over all binary rules")


if __name__ == "__main__":
    check_span()
    check_and()
    check_cosets()
    check_replay()
    check_pairs()
    check_edits()
    check_live()
    check_disabled()
