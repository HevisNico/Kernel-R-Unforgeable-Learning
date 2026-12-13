"""Enumerate the raw port covers separately from the signed exact-one models."""
from collections import Counter
from itertools import combinations, product
from cells import build, TRITS, CELLS, FALSE, TRUE
from direct import compile_rows
from frames import models, read
from history_windows import replay
from check_windows import raw_covers


def check_direct():
    rows = [tuple(x*y for x, y in zip(names, signs, strict=True))
            for d in (2, 3) for names in combinations((1, 2, 3), d)
            for signs in product((1, -1), repeat=d)]
    cases = covers = count = 0
    for d in range(3):
        for choice in combinations(rows, d):
            expected = {bits for bits in product(range(2), repeat=3) if all(
                sum(bits[abs(i)-1] == (i > 0) for i in row) == 1 for row in choice)}
            for mark in range(1, 4):
                info = compile_rows(3, choice, mark)
                got = set()
                for bits in raw_covers(info.board):
                    record = replay_bits(info, bits)
                    word = tuple(x-2 for x in record[:6:2])
                    assert word not in got and word[mark-1] == bits[0]
                    got.add(word)
                    covers += 1
                    for k, x in enumerate(record):
                        sign = info.decode(k, x)
                        assert word[abs(sign)-1] == (sign > 0)
                        count += 1
                assert got == expected
                cases += 1
    print(cases, 'direct signed boards,', covers, 'covers,', count, 'literal gains.')


def replay_bits(info, bits):
    inst = info.board
    end, gains = replay(inst.repaired_order(bits))
    assert end == inst.universe and gains[:2] == (2, 0) and gains[-2:] == (0, 0)
    assert all(gains[:-2:2]) and not any(gains[1:-2:2])
    assert all(sum(gains[j:j+6]) == 7 for j in range(2, len(gains)-2, 6))
    rec = gains[2:-2:6]
    assert set(rec) <= {2, 3} and len(rec) == len(info.literals) and not info.fixed
    return rec


def works(cnf, word):
    return all(any(word[abs(i)-1] == (i > 0) for i in row) for row in cnf)


def check_one(matrix, n, free, records=None):
    g = build(matrix, n, free)
    inst, net = g.info.board, g.net
    assert compile_rows(net.n, net.rows, labels_only=True).literals == g.info.literals
    base = inst.reference(0)
    incidence = Counter(p for s in base for p in s)
    overlap = Counter(frozenset(pair) for s in base for pair in combinations(s, 2))
    assert max(map(len, base)) == max(incidence.values()) == 3
    assert max(overlap.values()) == 1
    assert all(sum(incidence[p] == 3 for p in s) <= 1 for s in base)
    assert replay(base[:4])[0] == replay(inst.reference(1)[:4])[0]
    for b in (0, 1):
        ref = inst.reference(b)
        full, gains = replay(ref)
        assert full == inst.universe and gains[-1] == 1
        assert replay(ref[:-1])[0] == full-inst.last

    good = {ij: {w for w in product(range(2), repeat=n) if works(f, w)}
            for ij, f in matrix.items()}
    active = {ij for ij in CELLS if good[ij]}
    left = [set().union(*(good[i,j] for j in TRITS)) for i in TRITS]
    right = [set().union(*(good[i,j] for i in TRITS)) for j in TRITS]
    expected = Counter({(a, b): len(left[a])*len(right[b])*4**free for a, b in CELLS
                        if left[a] and right[b]})
    found = Counter()
    seen = set()
    for model in models(net):
        u, v = (read(model, t) for t in g.origins)
        a, b = (v-u) % 3, (-u-v) % 3
        found[a, b] += 1
        for bit, (side, bank, triple, colour) in net.tags.items():
            local = (a, b)[side]
            if bank != local:
                relative = net.relative[triple][local]
                assert model[bit] == (((u, v)[side]+relative) % 3 == colour)
        seen.add(model)
    assert found == expected and sum(found.values()) == len(seen)
    compatible = set()
    count = 0
    simultaneous = []
    for bits in raw_covers(inst):
        rec = replay_bits(g.info, bits)
        model = (0,) + tuple(x-2 for x in rec[:2*net.n:2])
        seen.remove(model)
        assert bits[0] == model[1]
        for k, x in enumerate(rec):
            sign = g.info.decode(k, x)
            assert model[abs(sign)] == (sign > 0)
            compatible.add((k, x))
            count += 1
        simultaneous.append(sum(rec[p] == x for p, x in g.blind()))
        if records is not None:
            (key,) = active
            records.setdefault(key, []).append((g, rec))
    assert not seen
    blind = g.blind()
    assert len(set(p for p, _ in blind)) == 9
    score = sum(t in compatible for t in blind)
    assert score == (9 if len(active) > 1 else 7 if active else 0)
    assert all(s == 6 for s in simultaneous)
    tested = 0
    for p, x in product(g.info.literals, (2, 3)):
        bad = g.excluded(p, x)
        if len(active) == 1 and (p, x) in compatible:
            assert not (active & bad)
        tested += 1
    return len(inst.universe), sum(found.values()), score, count, tested


def memory(records):
    actual = compatible = changed = transfers = 0
    for (a, b), entries in records.items():
        for g, rec in entries:
            bit = rec[g.early]-2
            assert bit == int((a+b+int(a != 0)) % 3 == 0)
            p, x = g.transfer(bit)
            assert p > g.early and g.net.owner[abs(g.info.literals[p])] == 1
            actual += rec[p] == x
            assert any(r[p] == x for _, r in entries)
            compatible += 1
            changed += rec[p] != x
            # Keep one relative right-hand spare value across all rotations.
            spare = int((a, b) == (2, 2))
            for u, v in CELLS:
                target = (a+u) % 3, (b+v) % 3
                choices = records[target]
                h = choices[0][0]
                out, gain = h.transfer(bit, (u, v))
                c = (b+v-a-u+spare) % 3
                idx = 2*(h.spares[1, target[1]][c]-1)
                assert any(r[out] == gain and r[idx] == 3 for _, r in choices)
                transfers += 1
    assert (actual, compatible, changed, transfers) == (32, 36, 4, 324)
    print('One earlier bit: actual hits', actual, 'of 36. Compatible hits', compatible,
          'of 36. Shifted transfers', transfers, 'of 324.')


def main():
    check_direct()
    results, records = [], {}
    for only in CELLS:
        matrix = {key: TRUE if key == only else FALSE for key in CELLS}
        results.append(check_one(matrix, 0, 1, records))
    assert len(set(results)) == 1
    print('Nine sole cells. Per board: ports, covers, separate hits, gains, tested answers.',
          results[0])
    print('Each of the 36 covers gives exactly six simultaneous hits out of nine.')
    memory(records)
    records.clear()
    cases = [
        ('none', {}, 0, 1),
        ('two diagonal cells', {(0, 0): TRUE, (2, 2): TRUE}, 0, 1),
        ('one row, two columns', {(1, 1): TRUE, (1, 2): TRUE}, 0, 1),
        ('one cell, three assignments', {(0, 2): ((1, -2),)}, 2, 1),
        ('one cell, two spare bits per side', {(2, 1): ((-1,),)}, 1, 2),
    ]
    for name, entries, n, free in cases:
        matrix = {key: entries.get(key, FALSE) for key in CELLS}
        print(name, check_one(matrix, n, free))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    main()
