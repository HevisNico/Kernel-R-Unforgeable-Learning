"""Arithmetic checks for the two approval modes, Python 3.10+.

All groups below are ADDITIVE with known coefficients, including the
large test. These are public fixtures, not a signing implementation.
"""
from collections import Counter, defaultdict
from itertools import product
from math import factorial
from pathlib import Path
from random import Random
from runpy import run_path

# Load the two adjacent reference files even under python -I.
schedule = run_path(str(Path(__file__).with_name("schedule.py")))
derive = run_path(str(Path(__file__).with_name("anchors.py")))["derive"]


def digits(rank, q, count):
    result = []
    for _ in range(count):
        rank, value = divmod(rank, q)
        result.append(value)
    assert rank == 0
    return tuple(result)


def value(poly, x, q):
    out = 0
    for a in reversed(poly):
        out = (out*x + a) % q
    return out


def answer(f, u, x, q):
    return value(f, x, q), value(u, x, q)


def check_joint():
    """3 independent bits to 2 key bits, 1 read, 1 comparison and T=2.

    All 8 sources, both orders and all 5^6 ranks. Normalised bits fixed.
    The key map is (A0+A2,A1+A2) in characteristic two.
    """
    q = 5
    first, second = defaultdict(Counter), defaultdict(Counter)
    count = 0
    for s, rank in product(range(2), range(q**6)):
        order = schedule["encode"](8, (s,), rank, q**6)
        (bit,), decoded = schedule["decode"](order, 1, q**6)
        assert bit == s and decoded == rank
        r, f1, f2, u0, u1, u2 = digits(decoded, q, 6)
        for a in product(range(2), repeat=3):
            k = (a[0] ^ a[2]) + 2*(a[1] ^ a[2])
            f, u = (k, f1, f2), (u0, u1, u2)
            b = (r + a[0] + 2*a[1] + 3*a[2] + 4*bit) % q
            c = tuple((v + 2*w) % q for w, v in zip(f, u))
            x = 1 + (b + c[0] + s) % 4
            y, v = answer(f, u, x, q)
            assert (v + 2*y) % q == value(c, x, q)
            # Choose the read after the first answer, then choose a new word.
            read = (y + v + c[2]) % 3
            view = (s, b, c, x, y, v, read, a[read])
            first[view][k] += 1
            rest = [j for j in range(1, 5) if j != x]
            z = rest[(a[read] + y + b) % 3]
            y2, v2 = answer(f, u, z, q)
            assert (v2 + 2*y2) % q == value(c, z, q)
            second[view + (z, y2, v2)][k] += 1
            count += 1
    assert count == 250000
    for records, size in ((first, 5), (second, 1)):
        assert len(records) * 4 * size == count
        assert all(len(h) == 4 and set(h.values()) == {size} for h in records.values())
    print(f"Joint test: {count:,} histories. {len(first):,} first and "
          f"{len(second):,} final views, respectively 5 and 1 histories per key.")


def check_shared_constant():
    """Condition on public columns. Enumerate private choices at two nodes.

    The second node selects its two points adaptively. Its opening of
    C0 must be the same as the first node's. Test the entire joint law.
    """
    q = 5
    c0, left, right = 3, (4, 1), (2, 0)
    rows = defaultdict(Counter)
    for k in range(4):
        u0 = (c0 - 2*k) % q
        for f1, f2, f3, f4 in product(range(q), repeat=4):
            path = []
            for columns, a, b in ((left, f1, f2), (right, f3, f4)):
                f = (k, a, b)
                u = (u0, (columns[0]-2*a) % q, (columns[1]-2*b) % q)
                selector = sum(map(sum, path))
                for x in (1 + selector % 2, 3 + (selector // 2) % 2):
                    y, v = answer(f, u, x, q)
                    assert (v + 2*y) % q == value((c0, *columns), x, q)
                    path.append((x, y, v))
            rows[tuple(path)][k] += 1
    assert len(rows) == q**4
    assert all(hist == Counter(range(4)) for hist in rows.values())
    print(f"Shared constant: {len(rows):,} two-node views, one completion per key.")

# The following large arithmetic fixture has no computational security.
Q = 103 * (1 << 250) + 1
BITS = Q.bit_length()


def public(pair):
    return tuple((b + 2*a) % Q for a, b in zip(*pair, strict=True))


def points(payload, bases):
    word, left, right = payload
    assert 0 <= word < 2**256
    packed = word
    for j, column in enumerate(left + right):
        assert 0 <= column < Q
        packed |= column << (256 + BITS*j)
    # Every field element has one canonical little-endian representative.
    digest = sum(b for j, b in enumerate(bases) if (packed >> j) & 1) % Q
    lo = digest % 2**255
    hi = digest >> 255
    return (1 + lo, 1 + 2**255 + hi)


def valid_address(path):
    if set(path) - {"L", "R"}:
        return False
    stage = len(path) - len(path.lstrip("R"))
    return len(path) - stage <= stage**2


def verify(root, c0, bases, path, word, proof):
    if not valid_address(path) or len(proof) != len(path) + 1:
        return False
    columns = root
    for depth, (payload, replies) in enumerate(proof):
        message, left, right = payload
        if not (0 <= message < 2**256 and len(left) == len(right) == len(replies) == 2):
            return False
        if not all(0 <= c < Q for c in left + right):
            return False
        for x, (a, v) in zip(points(payload, bases), replies):
            if not (0 <= a < Q and 0 <= v < Q):
                return False
            if (v + 2*a) % Q != value((c0, *columns), x, Q):
                return False
        if depth < len(path):
            columns = left if path[depth] == "L" else right
    return message == word


def parsed_example(rng, d, t):
    """Build and re-read a complete 1,920-block history with L=2."""
    n = 1920
    assert 8 * Q**(2*t+2) <= factorial(d)
    source = rng.randbytes(48)
    anchor = int.from_bytes(source, "little")
    normal = [rng.randrange(2) for _ in range(n)]
    x = normal.copy()
    for i in range(192):
        a, b = (anchor >> (2*i)) & 1, (anchor >> (2*i+1)) & 1
        normal[6*i] = normal[6*i+2] = 0
        for j, flip in enumerate((a, a, b, b, a ^ b, a ^ b)):
            x[6*i+j] = normal[6*i+j] ^ flip
    limit = Q**(2*t+2)
    s, rank = (1, 0, 1), rng.randrange(limit)
    order = schedule["encode"](d, s, rank, limit) + tuple(range(d, n))
    stream = [(i, x[i] ^ j) for i in order for j in (0, 1)] + ["E"]
    assert len(stream) == 2*n+1 and stream[-1] == "E"
    pi, bits = [], [None]*n
    for i in range(0, 2*n, 2):
        j, a = stream[i]
        assert bits[j] is None and a in (0, 1) and stream[i+1] == (j, 1-a)
        bits[j] = a
        pi.append(j)
    assert pi[d:] == list(range(d, n))
    recovered, parsed = schedule["decode"](pi[:d], 3, limit)
    assert recovered == s and parsed == rank
    positions = [6*i + delta for i in range(192) for delta in (0, 2)]
    raw = sum(bits[j] << i for i, j in enumerate(positions)).to_bytes(48, "little")
    assert raw == source and bits == x
    # Normalise again from the actual first occurrences, then compare Y
    # on 20 public rows per group, with two shared product classes.
    restored = bits.copy()
    for i in range(192):
        a, b = bits[6*i], bits[6*i+2]
        for j, flip in enumerate((a, a, b, b, a ^ b, a ^ b)):
            restored[6*i+j] ^= flip
        for row in range(20):
            j = 6*i + row % 2
            m = 6*i + 2 + (row // 2) % 2
            h = 6*i + 4 + (row // 4) % 2
            v = 1152 + (2*i + row) % 384
            w = 1536 + (2*i + 7*row) % 384
            prod = bits[v] & bits[w]
            assert (bits[j] ^ bits[m] ^ bits[h] ^ prod) == (
                restored[j] ^ restored[m] ^ restored[h] ^ (restored[v] & restored[w]))
    assert restored == normal
    key = int.from_bytes(derive(raw), "little")
    data = digits(parsed, Q, 2*t+2)
    f, u = (key, *data[1:1+t]), data[1+t:]
    assert len(f) == len(u) == t+1
    return f, u


def check_tree():
    rng = Random(85)
    f, u = parsed_example(rng, 1022, 16)
    columns = public((f, u))
    for x in range(1, 17):
        a, v = answer(f, u, x, Q)
        assert (v + 2*a) % Q == value(columns, x, Q)
    f, u = parsed_example(rng, 239, 2)
    print("Both 1,920-block parsing fixtures and the 16 fixed approvals checked.")
    c0, *root = public((f, u))
    bases = [rng.randrange(1, Q) for _ in range(256 + 4*BITS)]

    def fresh():
        return tuple(tuple(rng.randrange(Q) for _ in range(2)) for _ in range(2))

    stack = [("", (f[1:], u[1:]))]
    issued = {}
    peak = longest = 0
    for i in range(1, 1025):
        path, (a, b) = stack.pop()
        assert path not in issued and valid_address(path)
        left, right = fresh(), fresh()
        word = rng.getrandbits(256)
        payload = word, public(left), public(right)
        replies = tuple(answer((f[0], *a), (u[0], *b), x, Q)
                        for x in points(payload, bases))
        issued[path] = payload, replies
        for suffix, child in (("R", right), ("L", left)):
            if valid_address(path + suffix):
                stack.append((path + suffix, child))
        proof = [issued[path[:j]] for j in range(len(path)+1)]
        assert verify(root, c0, bases, path, word, proof)
        assert not verify(root, c0, bases, path, word ^ 1, proof)
        assert not verify(root, c0, bases, path, word, proof[:-1])
        bad_reply = (((replies[0][0]+1) % Q, replies[0][1]), replies[1])
        assert not verify(root, c0, bases, path, word, proof[:-1] + [(payload, bad_reply)])
        bad = ((replies[0][0] + Q, replies[0][1]), replies[1])
        assert not verify(root, c0, bases, path, word, proof[:-1] + [(payload, bad)])
        stage = len(path) - len(path.lstrip("R"))
        assert len(stack) <= stage**2 + 1 and len(path) <= stage**2 + stage
        peak = max(peak, len(stack))
        longest = max(longest, len(path))
    assert list(issued)[:6] == ["", "R", "RL", "RR", "RRL", "RRLL"]
    assert not valid_address("L") and not valid_address("RLL")
    print(f"Tree: {len(issued):,} paths verified, longest address {longest}, "
          f"peak {peak} pending openings. Four negative controls per path.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check_joint()
    check_shared_constant()
    check_tree()
