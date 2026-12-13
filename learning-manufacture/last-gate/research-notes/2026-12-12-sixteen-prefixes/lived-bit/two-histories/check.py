"""Check two histories against the blocked-pair and regular M2 implementations."""
from collections import Counter, defaultdict
from dataclasses import replace
import importlib.util
from itertools import permutations, product
from math import log2, log
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[1]


def dot(x, y):
    return (x & y).bit_count() & 1


def bits(x, n):
    return tuple((x >> j) & 1 for j in range(n))


def sign(x):
    return 1 - 2 * x


def load_sibling(relative):
    path = ROOT / relative
    spec = importlib.util.spec_from_file_location("kr_" + path.stem, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def compile_host(lib, n):
    """Truth-table fixture for tiny tests. The proof uses a circuit evaluator.
    Public orientations are t[0:2**n] and r[0:n]. Private ones are w[0:n], b.
    The acceptance wire is t[w]. A separate unused XNOR wire is filled last.
    """
    tlen = 1 << n
    inputs = tlen + 2 * n + 1
    r = list(range(tlen, tlen + n))
    w = list(range(tlen + n, tlen + 2 * n))
    b = inputs - 1
    gates = []

    def nor(*args):
        gates.append(tuple(args))
        return inputs + len(gates) - 1

    def conj(x, y):
        return nor(nor(x), nor(y))

    def xor(x, y):
        return nor(nor(x, y), conj(x, y))

    def select(bit, left, right):
        return nor(nor(conj(nor(bit), left), conj(bit, right)))

    values = list(range(tlen))
    for bit in w:
        values = [select(bit, a, c) for a, c in zip(values[::2], values[1::2])]
    acceptance, = values
    z = b
    for u, v in zip(r, w):
        z = xor(z, conj(u, v))
    complement = nor(z)
    circuit = lib.Circuit(inputs, tuple(gates), acceptance)

    class Observe(lib.Builder):
        index = 0

        def copies(self, xs, count):
            if self.index == complement:
                assert count == 0
                self.flush_index = len(self.edges)
                self.tap = tuple(xs)
            self.index += 1
            return super().copies(xs, count)

    builder = Observe()
    plan = builder.build(circuit)
    assert builder.index == inputs + len(gates)
    edges = list(plan.triples)
    tap = edges.pop(builder.flush_index)
    assert tap == builder.tap
    assert builder.flush_index > plan.pairs[-1] + 1
    assert all(set(tap).isdisjoint(e) for e in edges[builder.flush_index:])
    edges.append(tap)
    plan = replace(plan, triples=tuple(edges))
    assert plan.check_shape() == 3
    return plan, tap


def openings(flow, n, t, r, z):
    """Translate a public acceptance record into a marked 3-CNF on (w,b).

    The tiny fixtures have at most three variables. Pad short clauses by
    repeating a literal. No copy of the private word enters the public input.
    """
    assert 1 <= n <= 2
    clauses = []
    for w in range(1 << n):
        word = bits(w, n)
        # This disjunction is false exactly on w.
        clause = [(-i if bit else i) for i, bit in enumerate(word, 1)]
        if (t >> w) & 1:
            parity = sum(v * u for v, u in zip(word, bits(r, n))) % 2
            clause.append(n + 1 if z ^ parity else -(n + 1))
        clauses.append(tuple((clause * 3)[:3]))
    return flow.check_formula(n + 1, clauses, marked=n + 1, raw=False)


def physical(lib, n, regular=False, flow=None):
    base, tap = compile_host(lib, n)
    plan = lib.regularize(base) if regular else base
    if regular:
        assert plan.check_shape() == 3
        assert set(Counter(i for e in plan.triples for i in e).values()) == {3}
    full = frozenset(range(plan.ports))
    slot = len(base.triples) - 2   # omission removes the first slot
    assert plan.triples[slot + 1] == tap
    active = frozenset(range(base.ports))
    nwords = 1 << n
    reference = None
    tested = pairs = successful = 0
    counts = Counter()
    for t, r in product(range(1 << nwords), range(nwords)):
        before, after = [], defaultdict(list)
        for w, b in product(range(nwords), range(2)):
            x = bits(t, nwords) + bits(r, n) + bits(w, n) + (b,)
            ref = lib.run(plan.ordered(x))
            if reference is None:
                reference = ref
                assert ref[0] == full
                assert all(not ref[1][i + d] for i in plan.pairs for d in (0, 1))
            assert ref == reference
            end, deltas = lib.run(plan.ordered(x, omit=True))
            valid = (t >> w) & 1
            z = int(bool(deltas[slot]))
            assert z == b ^ dot(w, r)
            assert deltas[slot] == (frozenset(tap) if z else frozenset())
            holes = set() if valid else set(plan.read)
            assert full - end == holes
            mid = frozenset().union(*deltas[:slot])
            assert active - mid == holes | (set(tap) if z else set())
            assert mid <= active
            if valid:
                before.append((w, b))
                after[z].append((w, b))
                successful += 1
                if r == 0:
                    assert b == z
            tested += 1
        assert len(before) == 2 * t.bit_count()
        for z in range(2):
            assert len(after[z]) == t.bit_count()
            assert all(b == z ^ dot(r, w) for w, b in after[z])
            if flow is not None:
                # Compare the feasible openings to the actual omission replays.
                labels = {b for _, b in after[z]}
                actual = openings(flow, n, t, r, z)
                assert actual == (''.join(map(str, sorted(labels))) or '-')
                counts[len(labels)] += 1
        if len(before) == 2:
            pairs += 1
            assert set(after) == {0, 1}
            assert after[0][0][0] == after[1][0][0]
            assert after[0][0][1] != after[1][0][1]
    print(f"M2 n={n}, regular={regular}, lessons={len(plan.triples)}, "
          f"ports={plan.ports}, reference/omission pairs={tested}, "
          f"accepted={successful}, two-history records={pairs}")
    if flow is not None:
        print(f"Regular opening checks n={n}, records={sum(counts.values())}, "
              f"impossible={counts[0]}, forced={counts[1]}, both={counts[2]}")


def entropy(p):
    return sum(-q * log2(q) for q in (p, 1 - p) if q)


def information():
    families = 0
    for n in range(1, 4):
        size = 1 << n
        for t in range(1, 1 << size):
            words = [w for w in range(size) if t >> w & 1]
            k = len(words)
            total = 0
            info = 0.0
            for r in range(size):
                counts = Counter((b ^ dot(w, r), b) for w in words for b in (0, 1))
                assert all(counts[z, 0] + counts[z, 1] == k for z in range(2))
                a = sum(sign(dot(w, r)) for w in words)
                assert sum(max(counts[z, 0], counts[z, 1]) for z in range(2)) == k + abs(a)
                total += a * a
                info += 1 - entropy(counts[0, 1] / k)
            assert total == size * k
            assert 1 / (2 * log(2) * k) - 1e-12 <= info / size <= 1 / k + 1e-12
            families += 1
    print(f"Information and optimal success, all {families} nonempty supports through n=3")


def arbitrary_decoders():
    n = 2
    size = 1 << n
    trials = 0
    for code in range(1 << (size * 2)):
        def d(r, z):
            return (code >> (2 * r + z)) & 1

        a = [sum(sign(d(r, z) ^ z) for z in (0, 1)) for r in range(size)]
        coefs = [sum(a[r] * sign(dot(w, r)) for r in range(size)) for w in range(size)]
        assert sum(c * c for c in coefs) <= (2 * size) ** 2
        for t in range(1, 1 << size):
            ws = [w for w in range(size) if t >> w & 1]
            corr = sum(sign(d(r, b ^ dot(w, r)) ^ b)
                       for r in range(size) for w in ws for b in (0, 1))
            assert corr == sum(coefs[w] for w in ws)
            trials += 1
    print(f"Exact correlation, all {trials} decoder and support combinations at n=2")


def compile_map(lib, n, erase):
    """Expose a vector output f(w), r. Hold one equal bundle until the last slot."""
    # The triangular permutation changes only w[0]. Erasing the last coordinate
    # leaves exactly two preimages. The first n inputs are w and the next n are r.
    m = 2 * n + 1
    w = list(range(n))
    r = list(range(n, 2 * n))
    gates = []

    def nor(*args):
        gates.append(tuple(args))
        return m + len(gates) - 1

    def conj(x, y):
        return nor(nor(x), nor(y))

    def xor(x, y):
        return nor(nor(x, y), conj(x, y))

    y = [xor(w[0], conj(w[1], w[2]))] + w[1:]
    if erase:
        y.pop()
    outputs = y + r
    z = m - 1
    for u, v in zip(r, w):
        z = xor(z, conj(u, v))
    complement = nor(z)
    uses = Counter(i for gate in gates for i in gate)
    uses.update(outputs + [complement])
    builder = lib.Builder()
    source = builder.masks(m)
    signals = []
    for i in range(m):
        raw = builder.read_pair(next(source), next(source), next(source))
        signals.append(builder.copies(raw, uses[i]))
    modes = builder.copies(builder.neg(builder.neg(tuple(source))), len(outputs))
    for k, gate in enumerate(gates, m):
        args = [signals[j].pop() for j in gate]
        port = builder.neg(*args) if len(gate) == 1 else builder.nor(*args)
        signals.append(builder.copies(port, uses[k]))
    read = [builder.neg(builder.nor(mask, signals[j].pop()))
            for j, mask in zip(outputs, modes)]
    tap = signals[complement].pop()
    assert not any(signals)
    builder.put(*tap)
    plan = lib.Schedule(tuple(builder.edges), tuple(builder.swaps), builder.p, read[0])
    assert plan.check_shape() == 3
    return plan, read, tap


def physical_map(lib, erase):
    n = 3
    plan, read, tap = compile_map(lib, n, erase)
    full = frozenset(range(plan.ports))
    records = defaultdict(list)
    ref = None
    for w, r, b in product(range(1 << n), range(1 << n), range(2)):
        x = bits(w, n) + bits(r, n) + (b,)
        current = lib.run(plan.ordered(x))
        if ref is None:
            ref = current
            assert ref[0] == full
            assert all(not ref[1][i + d] for i in plan.pairs for d in (0, 1))
        assert current == ref
        final, delta = lib.run(plan.ordered(x, omit=True))
        y = w ^ int(w & 6 == 6)
        expected = bits(y, n - int(erase)) + bits(r, n)
        holes = {v for bundle, bit in zip(read, expected) if bit == 0 for v in bundle}
        assert full - final == holes
        z = int(bool(delta[-1]))
        assert delta[-1] == (frozenset(tap) if z else frozenset())
        assert z == b ^ dot(r, w)
        records[final].append((z, w, b))
    for values in records.values():
        assert len(values) == 2 << int(erase)
        assert Counter(z for z, _, _ in values) == {0: 1 << int(erase), 1: 1 << int(erase)}
        assert len({w for _, w, _ in values}) == 1 << int(erase)
    print(f"Vector M2 n=3, erase={erase}, lessons={len(plan.triples)}, ports={plan.ports}, "
          f"reference/omission pairs={sum(map(len, records.values()))}, "
          f"records={len(records)}, histories per record={2 << int(erase)}")


def list_candidates(n, decide, u, rng):
    """Recover a list at threshold tau = 1/u. The decoder gets (r,z) only.
    All nonempty subset offsets are pairwise independent before sampling.
    A Walsh transform simultaneously evaluates every guessed parity pattern.
    """
    size = 1 << (4 * n * u * u).bit_length()
    seed = [rng.randrange(1 << n) for _ in range(size.bit_length() - 1)]
    offsets = [0]
    for v in seed:
        offsets.extend([a ^ v for a in offsets])
    answers = [0] * size
    for j in range(n):
        scores = [0]
        for offset in offsets[1:]:
            z = rng.getrandbits(1)
            scores.append(sign(decide(offset ^ (1 << j), z) ^ z))
        width = 1
        while width < size:
            for start in range(0, size, 2 * width):
                for i in range(start, start + width):
                    a, b = scores[i], scores[i + width]
                    scores[i], scores[i + width] = a + b, a - b
            width *= 2
        for g, vote in enumerate(scores):
            answers[g] |= (vote < 0) << j
    return sorted(set(answers))


def weights(n, decide, u, rng, candidates):
    """Dyadic threshold, fresh samples, conservative squared weights."""
    assert u > 0 and not u & (u - 1)
    # A power of two at least 64*u^2*len(candidates) suffices by Chebyshev.
    samples = 1 << (64 * u * u * len(candidates) - 1).bit_length()
    totals = [0] * len(candidates)
    for _ in range(samples):
        r, z = rng.getrandbits(n), rng.getrandbits(1)
        h = sign(decide(r, z) ^ z)
        for i, v in enumerate(candidates):
            totals[i] += h * sign(dot(v, r))
    lower = [max(0, a - samples // (4 * u)) ** 2 for a in totals]
    if sum(lower) > samples * samples:
        return {}, samples * samples
    return dict(zip(candidates, lower)), samples * samples


def recovery():
    # The hidden word is available only to the fixture and the test harness.
    rng = Random(130012)
    n = 5
    trials = 0
    for noise in (False, True):
        for hidden in (0, 3, 18, 31):
            def decide(r, z):
                return z ^ dot(r, hidden) ^ int(noise and r % 8 == 3)
            candidates = list_candidates(n, decide, 2, rng)
            masses, denominator = weights(n, decide, 2, rng, candidates)
            assert hidden in candidates
            assert 4 * masses.get(hidden, 0) >= denominator
            trials += 1
    print(f"Seeded list and weight smoke tests={trials} (clean and corrupted, n={n})")


def isolation():
    # All affine filters for each selected output width at n=1,2.
    cases = 0
    for n in (1, 2):
        size = 1 << n
        for t in range(1, 1 << size):
            ws = [w for w in range(size) if t >> w & 1]
            m = (2 * len(ws) - 1).bit_length()
            assert 2 * len(ws) <= 1 << m < 4 * len(ws)
            singles = total = 0
            for rows in product(range(size), repeat=m):
                hits = Counter(sum(dot(row, w) << j for j, row in enumerate(rows)) for w in ws)
                singles += sum(x == 1 for x in hits.values())
                total += 1 << m
            assert 8 * singles >= total
            cases += 1
    print(f"Exact affine isolation probability bound on {cases} nonempty supports through n=2")


def pivot():
    """Balanced two-word restrictions. All positions except 0 and 1 are public.
    Compare an adjacent and a separated product. Count label conflicts at fixed z.
    """
    def even(p):
        return sum(a > b for i, a in enumerate(p) for b in p[i+1:]) % 2 == 0

    def mul(a, b):
        return tuple(a[j] for j in b)

    def evaluate(word):
        result = identity
        for g in word:
            result = mul(result, g)
        return result

    group = [p for p in permutations(range(5)) if even(p)]
    identity = group[0]
    assert len(group) == 60 and identity == tuple(range(5))
    identifiable = [0, 0]
    for g, a in permutations(group[1:], 2):
        # The remaining letters in canonical order complete a balanced word.
        tail = [p for p in group if p not in (identity, g, a)][:6]
        for mode, row in enumerate(((0, 1, 2), (0, 2, 1))):
            labels, pivots = defaultdict(set), defaultdict(set)
            for x, y in ((identity, g), (g, identity)):
                triple = (x, y, a)
                public = evaluate([triple[i] for i in row] + tail)
                bit = int(x == identity)
                pivots[public].add(bit)
                for b in (0, 1):
                    labels[public, b ^ bit].add(b)
            for public, values in pivots.items():
                assert labels[public, 0] == values
                assert labels[public, 1] == {1 ^ v for v in values}
            unique = all(len(v) == 1 for v in labels.values())
            assert unique == (mode == 1 and mul(a, g) != mul(g, a))
            identifiable[mode] += unique
    assert identifiable == [0, 3300]
    print("A5 two-word controls, 3422 settings per row, identifiable adjacent=0, separated=3300")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    lib = load_sibling("blocked-pairs/replay.py")
    flow = load_sibling("two-flows/regular_m2.py")
    information()
    arbitrary_decoders()
    isolation()
    recovery()
    pivot()
    for n in (1, 2):
        physical(lib, n, flow=flow)
        physical(lib, n, regular=True)
    physical_map(lib, False)
    physical_map(lib, True)
