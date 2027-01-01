"""Finite checks for Sections 9–13 and Appendices A–B. Python 3.10+.
Use python3 -I -B binary.py. All data are synthetic and public.
These checks cover algebra and small distributions, not computational hardness.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import comb
from random import Random


def parity(a):
    return a.bit_count() & 1


def unit(n, bits):
    """Row format. Bit j below the diagonal of row i encodes edge j -> i."""
    return tuple((1 << i) | ((bits >> comb(i, 2)) & ((1 << i)-1)) for i in range(n))


def mv(A, x):
    return sum(parity(row & x) << i for i, row in enumerate(A))


def row_sum(rows, bits):
    out = 0
    while bits:
        lsb = bits & -bits
        out ^= rows[lsb.bit_length()-1]
        bits ^= lsb
    return out


def mm(A, B):
    return tuple(row_sum(B, a) for a in A)


def counts(A):
    """Counts over the integers, including the empty source path."""
    out = [1]
    for i, row in enumerate(A[1:], 1):
        out.append(sum(out[j] for j in range(i) if row >> j & 1))
    return out


def path(A):
    return sum((c & 1) << i for i, c in enumerate(counts(A)))


def exhaustive():
    mats = {unit(4, i) for i in range(1 << comb(4, 2))}
    assert len(mats) == 64
    total = 0
    for A in mats:
        p = path(A)
        assert mv(A, p) == 1
        assert {mv(A, x) for x in range(16)} == set(range(16))
        seen = set()
        for U in mats:
            B = mm(A, U)
            seen.add(B)
            assert mv(U, path(B)) == p
            assert mv(B, path(B)) == 1
            total += 1
        assert seen == mats
    print(f"DAG uniformity: {total:,} ordered pairs, all 64 images per fixed graph.")
    # All graphs on five vertices with the prescribed order.
    hist = Counter()
    for i in range(1 << comb(5, 2)):
        A = unit(5, i)
        p = path(A)
        hist[p] += 1
        assert mv(A, p) == 1
    assert len(hist) == 16 and set(hist.values()) == {64}
    print("All 1,024 five-vertex graphs agree with path parity. The 16 parity vectors are equiprobable.")


def chain(g):
    """The five-bit prefix system as a lower unitriangular matrix."""
    rows = [1 << i for i in range(5*(1+len(g)))]
    for i, perm in enumerate(g):
        for j, k in enumerate(perm):
            rows[5*i+5+k] |= 1 << (5*i+j)
    return tuple(rows)


def transport():
    even = [p for p in permutations(range(5))
            if sum(p[i] > p[j] for i in range(5) for j in range(i+1, 5)) % 2 == 0]
    rng = Random(85)
    for _ in range(256):
        g = [rng.choice(even) for _ in range(7)]
        A = chain(g)
        u = unit(len(A), rng.getrandbits(comb(len(A), 2)))
        pos, expected = 0, 1
        for i, perm in enumerate(g, start=1):
            pos = perm[pos]
            expected |= 1 << (5*i+pos)
        assert mv(u, path(mm(A, u))) == expected
    print("256 five-bit chains survived right randomisation and unmasking.")


def lifted_wires():
    # Flatten the DAG into bounded-arity parity gates. The right-hand side
    # is the unit vector and the auxiliary wires carry the partial sums.
    rng = Random(1987)
    for n in range(2, 33):
        A = unit(n, rng.getrandbits(comb(n, 2)))
        x = path(A)
        for i in range(n):
            t = int(i == 0)
            for j in range(i):
                t ^= ((A[i] >> j) & 1) & ((x >> j) & 1)
            assert (x >> i) & 1 == t
    print("Local gate expansion agrees with the graph on 31 test sizes.")


def projected_approvals():
    # Conditional on fixed public scalar columns and a fixed DAG, for every
    # choice of the private bit there is just one mask. Changing that bit
    # translates the mask by the same nonzero path. Projected mask coordinates
    # suffice to test conditional distributions exactly.
    k = 3
    many = 1 << k
    total = used_twice = 0
    for public in range(1 << (k+2)):
        for first in range(many):
            histograms = []
            for key in range(many):
                hist = Counter()
                for pad0, pad1 in product(range(many), repeat=2):
                    def reply(j, m, pad):
                        # Bit i of q is the label chosen for bit i of m.
                        q = pad ^ (key & m)
                        a = parity(q)
                        z = parity(m & (key ^ public)) ^ parity(pad) ^ ((public >> (k+j)) & 1)
                        assert z ^ a == parity(public & (m | (1 << (k+j))))
                        return q, a, z
                    first_view = reply(0, first, pad0)
                    q, a, z = first_view
                    second = (first+q+2*a+4*z+public) % many
                    second_view = reply(1, second, pad1)
                    hist[first_view, second, second_view] += 1
                    total += 1
                    # A second response at the SAME slot would violate privacy.
                    repeated = reply(0, first ^ 1, pad0)
                    assert (q ^ repeated[0]) == (key & 1)
                    used_twice += 1
                histograms.append(hist)
            assert all(h == histograms[0] for h in histograms)
            assert len(histograms[0]) == 64
    print(f"Two adaptive approvals: {total:,} projected histories, identical laws for all 8 keys.")
    print(f"Reuse boundary confirmed on {used_twice:,} samples.")


def exact_table():
    # Tiny noninjective map on three-bit inputs. Conditional on the public
    # table AND the selected label, receipt laws do not depend on other labels.
    def f(x):
        return ((x >> 2) ^ ((x & 1) & ((x >> 1) & 1))) & 1

    laws = []
    for key in (0, 1):
        law = Counter()
        for p in (0, 1):
            for secrets in product(range(8), repeat=4):
                images = tuple(map(f, secrets))
                # One of the two choices is selected using only public data.
                b = images[0] ^ images[2]
                label = p ^ (b & key)
                witness = secrets[2*b + label]
                assert f(witness) == images[2*b+label]
                law[images, b, label, witness] += 1
        laws.append(law)
    assert laws[0] == laws[1]
    print(f"Exact certificate histograms agree on {sum(laws[0].values()):,} samples per key.")


def tri_host(rng, size):
    return [rng.sample(range(size), 5) for _ in range(2*size)]


def local_word(host, seed):
    def bit(i):
        return seed >> i & 1
    return tuple(bit(i) ^ bit(j) ^ bit(k) ^ (bit(u) & bit(v)) for i, j, k, u, v in host)


def receipt_fixture():
    # Sample public fixture for the local five-position predicate. This is
    # only a simulation of an honest measurement and disclosure policy.
    rng = Random(2026)
    d, k, t, length = 20, 8, 4, 32
    A = unit(d, rng.getrandbits(comb(d, 2)))
    host = tri_host(rng, length)
    key = rng.getrandbits(k)
    roots = [rng.getrandbits(d) for _ in range(k)]
    C = [mv(A, r) ^ (key >> i & 1) for i, r in enumerate(roots)]
    checks = 0
    for j in range(t):
        b = rng.getrandbits(1)
        pad = rng.getrandbits(k-1)
        pad |= (b ^ parity(pad)) << (k-1)
        assert parity(pad) == b
        v = rng.getrandbits(d)
        Q = mv(A, v) ^ b
        public, delivered = {}, {}
        for i in range(k):
            for choice in (0, 1):
                label = ((pad ^ (key if choice else 0)) >> i) & 1
                seeds = [rng.getrandbits(length) for _ in range(2)]
                public[i, choice] = tuple(local_word(host, u) for u in seeds)
                delivered[i, choice] = (label, seeds[label])
        m = rng.getrandbits(k)
        a = b ^ parity(key & m)
        z = v ^ row_sum(roots, m)
        assert mv(A, z) ^ a == Q ^ row_sum(C, m)
        q = 0
        for i in range(k):
            choice = m >> i & 1
            label, witness = delivered[i, choice]
            assert local_word(host, witness) == public[i, choice][label]
            q |= label << i
            checks += 1
        assert parity(q) == a
        all_zero = sum(delivered[i, 0][0] << i for i in range(k))
        all_one = sum(delivered[i, 1][0] << i for i in range(k))
        assert parity(all_zero) == b and all_zero ^ all_one == key
    print(f"Four synthetic slots: {checks} selected local receipts, all aggregate equations hold.")


def check_block_reduction():
    # Fix M, then enumerate its possible hidden descriptions. These are
    # proof variables only. The measured schedule stores M directly.
    rng = Random(137)
    g = unit(15, rng.getrandbits(comb(15, 2)))
    p = path(g)
    count = 0
    for nonzero in range(1, 16):
        for _ in range(8):
            T = [0] + [rng.getrandbits(15) for _ in range(3)]
            M = [1] + [mv(g, x) for x in T[1:]]
            hits = 0
            for b in range(8):
                coeffs = 1 | (b << 1)
                alternate_T = [0] + [v ^ (p if b >> j & 1 else 0)
                                      for j, v in enumerate(T[1:])]
                coeff = parity(coeffs & nonzero)
                assert row_sum(M, nonzero) == (
                    mv(g, row_sum(alternate_T, nonzero)) ^ coeff
                )
                hits += coeff
                count += 1
            assert hits == (8 if nonzero == 1 else 4)
    print(f"Block identities: {count:,} checks, survival factor 1 or 1/2.")


def check_dimension_count():
    # Dimension estimate for the restriction of monomials to the set of
    # jointly correct inputs. This counts monomials, not possible circuits.
    # B=48, degree 1, 32 complete blocks. The degree cost of a subset with
    # a variables in one block is at most min(a, B-a+2).
    b, k = 48, 32
    block = Counter()
    for a in range(b+1):
        block[min(a, b-a+2)] += comb(b, a)
    assert sum(block.values()) == 1 << b
    assert sum(v*w for v, w in block.items()) <= (b//2-1)*(1 << b)
    counts = {0: 1}
    for _ in range(k):
        out = Counter()
        for a, v in counts.items():
            for j, w in block.items():
                out[a+j] += v*w
        counts = out
    n = b*k
    assert sum(counts.values()) == 1 << n
    lower_dim = total_represented = 0
    best, threshold = 1 << n, 0
    for t in range(n//2+1):
        lower_dim += comb(n, t)
        total_represented += counts.get(t, 0)
        current = lower_dim + (1 << n) - total_represented
        if current < best:
            best, threshold = current, t
    ratio = Fraction(best, 1 << n)
    assert threshold == 733 and Fraction(557, 10_000) < ratio < Fraction(558, 10_000)
    print(f"Dimension count, degree 1 and {n} input bits: "
          f"bound {float(ratio):.8g}, threshold {threshold}.")


def normalise(s, word):
    length = 100*s
    normal = []
    rest = []
    key = 0
    for i in range(s):
        start = 3*length*i
        a, b = word[start], word[start+length]
        key |= (a + 2*b) << (2*i)
        for j, flip in enumerate((a, b, a ^ b)):
            block = word[start+j*length:start+(j+1)*length]
            changed = [val ^ flip for val in block]
            normal.extend(changed)
            rest.extend(changed[int(j < 2):])
    shared = word[3*s*length:]
    normal.extend(shared)
    rest.extend(shared)
    return key, rest, normal


def terminal(s, word):
    # A specific fixed grouped host, 10L rows in each group.
    length = 100*s
    shared = s*length
    for i in range(s):
        base = 3*i*length
        for j in range(10*length):
            a = base + j % length
            b = base + length + (j + j//length) % length
            c = base + 2*length + (3*j + i) % length
            u = 3*shared + (i*length+j) % shared
            v = 4*shared + (i*length+7*j) % shared
            yield word[a] ^ word[b] ^ word[c] ^ (word[u] & word[v])


def example(s):
    n, d, p = 500*s*s, 5*s, 20*s
    wcols = (n-2*s+p-1)//p
    assert wcols == 25*s
    groups = (comb(d, 2)+2)//3
    used = 4*groups + 2*(d*(p-1) + d*(wcols+3*s) + s)
    assert used == 480*s*s - 8*s + 4*groups <= n
    rng = Random(400+s)
    x = [rng.getrandbits(1) for _ in range(n)]
    order = list(range(n))
    cursor = 0
    catalogue = list(permutations(range(4)))[:8]
    dag = rng.getrandbits(comb(d, 2))
    for j in range(groups):
        block = catalogue[(dag >> (3*j)) & 7]
        order[cursor:cursor+4] = [cursor+v for v in block]
        cursor += 4
    while cursor < used:
        b = rng.getrandbits(1)
        order[cursor:cursor+2] = [cursor+b, cursor+1-b]
        cursor += 2
    assert cursor == used
    # Observe the actual ordered, complementary lessons in each pair.
    lessons = [(j, x[j] ^ bit) for j in order for bit in (0, 1)]
    observed = [None]*n
    pi = []
    for i in range(0, 2*n, 2):
        j, a = lessons[i]
        assert observed[j] is None and lessons[i+1] == (j, 1-a)
        observed[j] = a
        pi.append(j)
    assert observed == x and pi[used:] == list(range(used, n))
    key, W, x0 = normalise(s, observed)
    assert len(W) == n-2*s
    assert list(terminal(s, x0)) == list(terminal(s, observed))
    decoded = 0
    for j in range(groups):
        q = tuple(pi[4*j+k]-4*j for k in range(4))
        decoded |= catalogue.index(q) << (3*j)
    assert decoded == dag and decoded < 1 << comb(d, 2)
    g = unit(d, decoded)
    offset = 4*groups
    bits = []
    for i in range(offset, used, 2):
        b = pi[i]-i
        assert b in (0, 1) and pi[i+1] == i+1-b
        bits.append(b)
    pos = 0

    def read(length):
        nonlocal pos
        pos += length
        return sum(b << i for i, b in enumerate(bits[pos-length:pos]))

    M = [1] + [read(d) for _ in range(p-1)]
    R = [read(d) for _ in range(wcols+3*s)]
    pads = read(s)
    assert pos == len(bits)
    assert mv(g, path(g)) == 1
    facts = [sum(b << i for i, b in enumerate(W[j:j+p])) for j in range(0, len(W), p)]
    root_bits = [(key >> i) & 1 for i in range(2*s)]
    slot_bits = [(pads >> j) & 1 for j in range(s)]
    values = facts + root_bits + slot_bits
    columns = [mv(g, r) ^ row_sum(M, v)
               for r, v in zip(R, values, strict=True)]
    for i, v in enumerate(facts):
        assert mv(g, R[i]) ^ row_sum(M, v) == columns[i]
    # One fresh challenge per slot. The next one uses the prior public reply.
    challenge = rng.getrandbits(2*s)
    for j in range(s):
        pos_j = wcols+2*s+j
        a = slot_bits[j] ^ parity(key & challenge)
        z = R[pos_j] ^ row_sum(R[wcols:wcols+2*s], challenge)
        rhs = columns[pos_j] ^ row_sum(columns[wcols:wcols+2*s], challenge)
        assert mv(g, z) ^ a == rhs
        challenge = (z ^ a ^ j) % (1 << (2*s))
    print(f"End to end: {used:,}/{n:,} blocks, {wcols} history columns, "
          f"{2*s} key bits, {s} approvals of {d+1} bits each.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required. Run without -O.")
    exhaustive()
    transport()
    lifted_wires()
    check_dimension_count()
    check_block_reduction()
    for size in (2, 4, 8):
        example(size)
    projected_approvals()
    exact_table()
    receipt_fixture()
    print("All checks passed. These checks do not prove hardness.")
