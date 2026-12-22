"""Finite checks for 'Can a later write separate two identical codes?'

Run with python3 -B updates.py on Python 3.10 or later. These small instances
test the algebra and the uniqueness argument. We also exercise address
dimensions from the proof with larger random tables.
"""
from collections import Counter
from itertools import combinations, product
from math import prod
from random import Random


def tag(js, xs, ys):
    return sorted(zip(js, xs)) == list(enumerate(ys))


def field_or(bits):
    assert all(v in (0, 1) for v in bits)
    result = (1 - prod(1 - v for v in bits)) % 3
    assert result == int(any(bits))
    return result


def reduced_instance(js, xs, ys, split=False):
    # Three blocks, two active locations per block, two rows per location.
    # Each row has a two-bit parity interval and a one-bit spare interval.
    # The short intervals test the paired writes separately from the
    # probabilistic argument that finds a common layout.
    def parity(z):
        return (z & 3).bit_count() & 1

    for block, active in enumerate(((1, 3), (2, 0), (3, 0))):
        base = [1 + (i + i//2 + block) % 2 for i in range(8)]
        target = base.copy()
        for j, d in enumerate(active):
            for q, bit in enumerate((j, ys[j])):
                z = 2*d + q
                target[z] |= (3 ^ base[z]) if bit == 0 else 4
                assert parity(target[z]) == bit
        reference = tuple(target)
        guesses = []
        for j, x in zip(js, xs):
            guesses.append([(d, e, u, v) for d, e, u, v in
                            product(range(4), range(4), range(8), range(8))
                            if (split or d == e) and (parity(u), parity(v)) == (j, x)])
        # Keep every filler location in the list. Even bad guesses can
        # hit a filler, hit the same location twice, or use zero masks.
        outputs = Counter()
        for records in product(*guesses):
            state = [v if i//2 not in active else 0 for i, v in enumerate(base)]
            for d, e, u, v in records:
                state[2*d] |= u
                state[2*e+1] |= v
            outputs[tuple(state)] += 1
        assert outputs.total() == (65536 if split else 4096)
        yield reference, outputs


def local_checks():
    cases = hits = pairs = choices = 0
    for js, xs, ys in product(product(range(2), repeat=2), repeat=3):
        verdict = tag(js, xs, ys)
        blocks = list(reduced_instance(js, xs, ys))
        choices += sum(counts.total() for _, counts in blocks)
        for ref, counts in blocks:
            assert counts[ref] == int(verdict)
        # Equality forces both effects to be the reference. Enumerate
        # all two-color assignments to the genuine orders, including
        # assignments that may coincide on duplicate presentations.
        for colors in product(range(2), repeat=3):
            values = []
            for i, j in combinations(range(3), 2):
                di, ci = blocks[i]
                dj, cj = blocks[j]
                # Compare two versions by extending their block counters
                # with the unchanged reference block on the other side.
                left = Counter({(u, dj): c for u, c in ci.items()})
                right = Counter({(di, v): c for v, c in cj.items()})
                size = sum(c * right[u] for u, c in left.items())
                assert size == int(verdict)
                values.append(size * (colors[i] == colors[j]))
                pairs += 1
            assert field_or(values) == verdict
        cases += 1
        hits += verdict
    assert (cases, hits) == (64, 8)
    print(f"Local comparison: {cases} inputs, {hits} true, {choices} assignments,"
          f" {pairs} colored pair checks")

    # If two rows of one group can choose their locations separately,
    # the correct tags and the wrong payloads can be permuted independently.
    js, xs, ys = (0, 1), (1, 0), (0, 1)
    assert not tag(js, xs, ys)
    assert all(c[r] == 0 for r, c in reduced_instance(js, xs, ys))
    hits = [c[r] for r, c in reduced_instance(js, xs, ys, split=True)]
    assert hits == [1, 1, 1]
    print(f"Independent locations: one wrong payload order fools {len(hits)} blocks")


def larger_groups():
    # Keep the address dimensions and exact layer size. The small test
    # uses longer intervals relative to w than the asymptotic lemma.
    w, K, P, L = 13, 4, 128, 32
    n, m = 1 << w, (1 << w) * w
    H = n // (2*K*P)
    a = H.bit_length()-1
    assert H == 1 << a and 2*H*P*K == n and P*w == 4*w*L
    t0 = m // (2*L)
    for mode in ("concentrated", "scattered"):
        rng = Random(1809)
        if mode == "concentrated":
            # All the allowed cells would be in block zero without shifts.
            allowed = {i for i in range(m) if (i//w) % (2*H*K) < 2*H}
        else:
            allowed = set(rng.sample(range(m), m//4))
        assert len(allowed) == m//4
        base = {i for i in range(m) if i not in allowed and rng.randrange(2)}
        order = list(range(P*w))
        for _ in range(100):
            shifts = [rng.randrange(2*H*K) for _ in range(P)]
            rng.shuffle(order)

            def address(b, q, d):
                return q*(2*H*K) + ((b*2*H+d) ^ shifts[q])

            def intervals(b, d):
                cells = [address(b, i//w, d)*w+i % w for i in order]
                return [cells[z:z+L] for z in range(0, len(cells), L)]

            assert {address(b, q, d) for b, q, d in
                    product(range(K), range(P), range(2*H))} == set(range(n))
            good = [[d for d in range(2*H)
                     if all(not allowed.isdisjoint(iv) for iv in intervals(b, d))]
                    for b in range(K)]
            if min(map(len, good)) >= H:
                break
        else:
            raise AssertionError("no usable layout in this seeded run")
        active = [rng.sample(g, H) for g in good]
        reserved = set()
        pairs = {}
        for b, j in product(range(K), range(H)):
            iv = intervals(b, active[b][j])
            for i in range(2*a):
                left, right = iv[2*i:2*i+2]
                u = next(x for x in left if x in allowed)
                v = next(x for x in right if x in allowed)
                reserved.update((u, v))
                pairs[b, j, i] = (left, u, v)
        r = 2*a*K*H
        assert len(reserved) == 2*r and r <= t0
        for t in (t0, len(allowed)//2, len(allowed)-t0):
            fixed = base | set(sorted(allowed-reserved)[:t-r])
            for ys in ([0]*H, [H-1]*H, [rng.randrange(H) for _ in range(H)]):
                written = fixed.copy()
                for (b, j, i), (left, u, v) in pairs.items():
                    bit = ((j << a | ys[j]) >> (2*a-1-i)) & 1
                    written.add(u if len(fixed.intersection(left)) % 2 != bit else v)
                assert base <= written and (written-base) <= allowed
                assert len(written-base) == t
                for b, j in product(range(K), range(H)):
                    decoded = 0
                    for left in intervals(b, active[b][j])[:4*a:2]:
                        decoded = 2*decoded + len(written.intersection(left)) % 2
                    assert (decoded >> a, decoded % H) == (j, ys[j])
        print(f"Allowed cells ({mode}): {len(allowed)}/{m},"
              f" exact writes {t0}, {len(allowed)//2}, {len(allowed)-t0}")


def apply(js, xs, h):
    table = [0] * h
    for j, x in zip(js, xs):
        table[j] |= x
    return tuple(table)


def masks():
    # One-bit tags. Three blocks. Each reference row has two bits,
    # so the first table can use any of the three nonzero row values.
    base = list(product((1, 2, 3), repeat=2))
    tested = pairs = verdicts = 0
    for js, xs, ys in product(product(range(2), repeat=2), repeat=3):
        valid = tag(js, xs, ys)
        ways = {}
        for r in base:
            s = tuple(a ^ b for a, b in zip(r, ys))
            ways[r] = sum(apply(js, z, 2) == r and
                          apply(js, tuple(a ^ b for a, b in zip(z, xs)), 2) == s
                          for z in product(range(4), repeat=2))
            assert ways[r] == int(valid)
            tested += 16
        for tape in product(base, repeat=3):
            # Two independent encoder colors, one per table. Equality
            # in both is needed. The first retains a bit of order.
            first = [int(j == 0 and js[0] == 1) for j in range(3)]
            second = [0] * 3
            bits = []
            for i, j in combinations(range(3), 2):
                bits.append(ways[tape[i]] * ways[tape[j]]
                            * (first[i] == first[j]) * (second[i] == second[j]))
                pairs += 1
            assert field_or(bits) == valid
            verdicts += 1
    print(f"Two shares: {tested} mask assignments, {pairs} pair checks,"
          f" {verdicts} OR checks")


def agreement():
    # A common write splits two orders while leaving the table readable.
    def code(t, order):
        return t, (t & 1) * (order[0] & 1)

    p, q = (0, 1), (1, 0)
    assert code(0, p) == code(0, q)
    assert code(1, p) != code(1, q)
    assert code(1, p)[0] == code(1, q)[0]
    # The canonical updater can always emit a valid code for the new
    # table (choose an order beginning with zero).
    assert code(code(0, q)[0] | 1, p) == code(1, p)
    m, K = 8, 8
    budget = 1 << (m+1)
    names = 0
    for t in range(1 << m):
        special = (t & (K-1)) == K-1
        names += K if special else 1
        assert (t ^ (t | (K-1))).bit_count() <= 3
    assert names == 480 and names <= budget
    # Keep one reserved cell fixed at zero. No choice of three writes
    # among the other seven can reach the exceptional set.
    untouched = [sum(1 << i for i in cells)
                 for cells in combinations(range(1, m), 3)]
    assert all((u & (K-1)) != K-1 for u in untouched)
    print(f"Common write splits a code. Exceptional set needs {names}/{budget}"
          f" names and misses all {len(untouched)} tables of a layer.")


def same_pair():
    # Canonical restricted growth strings for partitions on four orders.
    partitions = [v for v in product(range(4), repeat=4)
                  if v[0] == 0 and max(v) > 0
                  and all(v[i] <= 1 + max(v[:i]) for i in range(1, 4))]
    assert len(partitions) == 14
    trials = 0
    for before, after in product(partitions, repeat=2):
        i, j = next((i, j) for i, j in combinations(range(4), 2)
                    if before[i] != before[j])
        if after[i] == after[j]:
            k = next(k for k in range(4) if after[k] != after[i])
            if before[k] == before[i]:
                i = k
            else:
                j = k
        assert before[i] != before[j] and after[i] != after[j]
        trials += 1
    # A finite equality case for the budget. This parity example
    # checks the count, independently of the layer hypothesis.
    counts = [3 if x.bit_count() % 2 else 1 for x in range(256)]
    assert sum(counts) == 512
    assert counts.count(1) == sum(v-2 for v in counts if v > 2)
    print(f"Same pair: {trials} pairs of nonconstant partitions on four orders")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    local_checks()
    larger_groups()
    masks()
    agreement()
    same_pair()
