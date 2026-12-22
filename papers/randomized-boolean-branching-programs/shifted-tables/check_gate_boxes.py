"""Finite checks for Searching a circuit through its gate operands.

Python 3.10+ and the standard library. Masks encode vectors over F_2.
The compiler accepts (2) in the note, after the choice of coordinates.
The suffix bases and representative search do not enumerate all words.
The separate small reference tests do.
"""

from collections import Counter, defaultdict
from itertools import combinations, product


def unit(i):
    return 1 << i


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def xor_rows(mask, rows):
    out = 0
    for i in indices(mask):
        out ^= rows[i]
    return out


def dot(u, v):
    return (u & v).bit_count() & 1


class LinearMap(list):
    """Sparse column index as well as rows for the reverse pass."""

    def __init__(self, rows):
        super().__init__(rows)
        self.columns = [0] * len(rows)
        for i, mask in enumerate(rows):
            for j in indices(mask):
                self.columns[j] |= unit(i)


def apply(rows, vector):
    if isinstance(rows, LinearMap):
        return xor_rows(vector, rows.columns)
    return sum(dot(row, vector) << i for i, row in enumerate(rows))


def insert(basis, value):
    while value:
        i = value.bit_length() - 1
        if i not in basis:
            basis[i] = value
            return True
        value ^= basis[i]
    return False


def canonical(rows):
    basis = {}
    for row in rows:
        insert(basis, row)
    keys = sorted(basis)
    for i in keys:
        for j in keys:
            if j > i and basis[j] & unit(i):
                basis[j] ^= basis[i]
    return tuple(basis[i] for i in keys)


def span(rows):
    return [xor_rows(t, rows) for t in range(unit(len(rows)))]


def compile_maps(bits, stages, checks, output):
    """Compile a linear state on (1, Y_ik) tensor (1, word bits).

    Bit 0 of a formal affine mask is the constant. Bits 1..bits are word
    variables. Each stage gives positions followed by product triples
    (left mask, right mask, mask of earlier products added on the right).
    A check or output is (affine mask, mask of products).
    """
    assert sorted(i for pos, _ in stages for i in pos) == list(range(1, bits + 1))
    w = bits + 1
    gates = sum(len(gs) for _, gs in stages)
    size = (1 + gates * w) * w
    maps = []
    first = 0
    for pos, group in stages:
        layer = {}
        for letter in range(unit(len(pos))):
            values = 1 | sum(unit(pos[i]) for i in indices(letter))
            coords = [unit(j) for j in range(w)]
            for j in pos:
                coords[j] = dot(values, unit(j))
            coeff = [unit(i) for i in range(1 + gates * w)]
            for i, (left, raw, earlier) in enumerate(group, first):
                assert set(indices(left)) <= {0, *pos}
                assert raw < unit(w) and earlier < unit(i)
                for k in range(w):
                    row = (raw >> k) & 1
                    for j in indices(earlier):
                        row ^= coeff[1 + j * w + k]
                    coeff[1 + i * w + k] = row if dot(left, values) else 0
            # Tensor product of the two linear maps for this fixed letter.
            rows = []
            for entry in coeff:
                base = sum(unit(k * w) for k in indices(entry))
                rows.extend(base << (r.bit_length() - 1) if r else 0 for r in coords)
            layer[letter] = LinearMap(rows)
        first += len(group)
        maps.append(layer)

    def form(pair):
        raw, terms = pair
        assert raw < unit(w) and terms < unit(gates)
        return raw ^ sum(unit((1 + i * w + k) * w + k)
                         for i in indices(terms) for k in range(w))

    return size, maps, tuple(map(form, checks)), form(output)


def suffix_bases(size, maps, checks):
    """One basis of actual suffix matrices per layer, including the unit row."""
    suffix = [None] * (len(maps) + 1)
    suffix[-1] = [(1,) + checks]
    for i in reversed(range(len(maps))):
        suffix[i] = []
        basis = {}
        for suffix_map in suffix[i + 1]:
            for matrix in maps[i].values():
                rows = tuple(xor_rows(row, matrix) for row in suffix_map)
                flat = sum(row << (j * size) for j, row in enumerate(rows))
                if insert(basis, flat):
                    suffix[i].append(rows)
    return suffix


def build_graph(program):
    size, maps, checks, _ = program
    suffix = suffix_bases(size, maps, checks)

    def signature(i, state):
        columns = [apply(matrix, state) for matrix in suffix[i]]
        masks = [sum(((column >> k) & 1) << j for j, column in enumerate(columns))
                 for k in range(len(checks) + 1)]
        rows = canonical(masks[1:])
        if len(canonical((*rows, masks[0]))) == len(rows):
            return None
        return rows

    root = signature(0, 1)
    assert root is not None
    states = {root: 1}
    graph = []
    widths = [1]
    for i, layer in enumerate(maps):
        edges, following = {}, {}
        for node, state in states.items():
            for letter, matrix in layer.items():
                dest = apply(matrix, state)
                label = signature(i + 1, dest)
                if label is not None:
                    edges[node, letter] = label
                    following.setdefault(label, dest)
        widths.append(len(following))
        graph.append(edges)
        states = following
    assert set(states) == {()}
    return root, graph, widths


def verify_and_search(program, root, graph):
    """Count all selected paths, testing only retained prefixes for outputs."""
    _, maps, checks, output = program
    counts, reps = {root: 1}, {root: [(1, ())]}
    for layer, edges in zip(maps, graph, strict=True):
        bases = defaultdict(dict)
        keep, total = defaultdict(list), Counter()
        for (source, letter), dest in edges.items():
            if source not in counts:
                continue
            total[dest] += counts[source]
            for state, prefix in reps[source]:
                vector = apply(layer[letter], state)
                if insert(bases[dest], vector):
                    keep[dest].append((vector, prefix + (letter,)))
        counts, reps = total, keep
    witness = None
    for state, path in reps.get((), ()):
        if apply(checks, state):
            return "invalid", path
        if dot(output, state):
            witness = path
    return counts.get((), 0), witness


def selected(root, graph, word):
    for edges, letter in zip(graph, word, strict=True):
        root = edges.get((root, letter))
        if root is None:
            return False
    return root == ()


def compare(program, records):
    """records is built independently by forward evaluation of all raw inputs."""
    root, graph, widths = build_graph(program)
    count, path = verify_and_search(program, root, graph)
    assert count == len(records)
    assert (path is not None) == any(records.values())
    if path is not None:
        assert records[path]
    _, maps, checks, output = program
    for word in product(*maps):
        state = 1
        for layer, letter in zip(maps, word):
            state = apply(layer[letter], state)
        valid = not apply(checks, state)
        assert selected(root, graph, word) == valid == (word in records)
        if valid:
            assert dot(output, state) == records[word]
    # The unrestricted graph should produce an actual counterexample if invalid.
    full = [{((), letter): () for letter in layer} for layer in maps]
    status, invalid = verify_and_search(program, (), full)
    if status == "invalid":
        assert invalid not in records
    else:
        assert status == len(records)
    return max(widths)


def one_check_search(program):
    """Two tensor factors suffice for a single residual, with no graph."""
    size, maps, (check,), output = program
    kept = [(1, ())]
    for layer in maps:
        basis, new = {}, []
        for state, path in kept:
            for letter, matrix in layer.items():
                dest = apply(matrix, state)
                square = sum(dest << (size*i) for i in indices(dest))
                if insert(basis, square):
                    new.append((dest, path + (letter,)))
        kept = new
    return next((p for v, p in kept if dot(output, v) and not dot(check, v)), None)


def shared(m):
    # The gates of page 6 read future control bits in their right operands.
    z = unit(2 * m + 1)
    stages = []
    for i in range(m):
        stages.append(([i + 1], [(unit(i + 1), unit(m + i + 1) ^ z, 0)]))
    for i in range(m):
        stages.append(([m + i + 1], [(unit(m + i + 1), unit(i + 1),
                                       unit(m + i - 1) if i else 0)]))
    stages.append(([2 * m + 1], []))
    program = compile_maps(2 * m + 1, stages, [(z, unit(m) - 1)], (0, unit(2*m - 1)))
    records = {}
    for raw in product(range(2), repeat=2 * m):
        p, q = raw[:m], raw[m:]
        parity = sum(x*y for x, y in zip(p, q)) % 2
        a = tuple(y ^ parity for y in q)
        w = 0
        for x, y in zip(p, a):
            w = y & (x ^ w)
        word = p + a + (parity,)
        assert word not in records
        assert p + tuple(y ^ parity for y in a) == raw
        records[word] = w
    witness = one_check_search(program)
    assert (witness is not None) == any(records.values())
    if witness is not None:
        assert records[witness]
    width = compare(program, records)
    assert width >= unit(m)
    return width


def chain(n, cutoff):
    stages, checks = [], []
    flags = [0] * (cutoff + 2)
    index = 0
    for i in range(n):
        pos, group = [i + 1], []
        if i < n - 1:
            pos.append(n + i + 1)
            z = unit(n + i + 1)
            group.append((unit(i + 1), unit(i + 2) ^ z, 0))
            checks.append((z, unit(index)))
            index += 1
        updated = flags.copy()
        for j in range(1, len(flags)):
            group.append((unit(i + 1), int(j == 1), flags[j-1] ^ flags[j]))
            updated[j] ^= unit(index)
            index += 1
        flags = updated
        stages.append((pos, group))
    program = compile_maps(2*n - 1, stages, checks, (0, flags[-1]))
    records, fibers = {}, Counter()
    for raw in product(range(2), repeat=n):
        controls = [raw[0]]
        word = []
        for p in raw[1:]:
            u = controls[-1] & p
            word.append(controls[-1] + 2*u)
            controls.append(p ^ u)
        word.append(controls[-1])
        assert tuple(word) not in records
        decoded = (word[0] & 1,) + tuple((word[i] & 1) ^ (word[i-1] >> 1)
                                          for i in range(1, n))
        assert decoded == raw
        records[tuple(word)] = sum(controls) > cutoff
        fibers[tuple(controls)] += 1
    for a in product(range(2), repeat=n):
        nullity = sum(a[:-1])
        feasible = not any(x & y for x, y in zip(a, a[1:]))
        assert fibers[a] == (unit(nullity) if feasible else 0)
        if feasible and sum(a) > cutoff:
            assert nullity >= cutoff
    assert compare(program, records) == 2
    return sum(records.values())


def omitted_and_free():
    # Input p,q,t. Controls p, p+pq. Use q and t as free bits. Left factors
    # are p and p+pq, right factors q and t. The omitted row checks p+pq.
    stages = [([1], [(2, 8, 0)]), ([2], [(4, 16, 0)]), ([3], []), ([4], [])]
    records = {(p, p ^ (p*q), q, t): (p ^ (p*q))*t
               for p, q, t in product(range(2), repeat=3)}
    program = compile_maps(4, stages, [(2 ^ 4, 1)], (0, 2))
    return compare(program, records)


def rank_checks():
    s = 3
    total = 0
    # All possible spaces M ker C in dimension three.
    spaces = {canonical(rows) for rows in product(range(unit(s)), repeat=s)}
    assert len(spaces) == 16
    for freedom in sorted(spaces):
        changes = [span(canonical(freedom + tuple(unit(j) for j in range(i+1, s))))
                   for i in range(s)]
        cache = {}
        for cols in product(range(unit(s)), repeat=s):
            choices = tuple(tuple(sorted(col ^ u for u in group))
                            for col, group in zip(cols, changes))
            if choices not in cache:
                cache[choices] = min(len(canonical(c)) for c in product(*choices))
            forced = sum(cols[i] not in span(canonical(cols[i+1:] + tuple(changes[i])))
                         for i in range(s))
            assert forced == cache[choices]
            total += 1
    return total


def regular_groups(m):
    n = 4*m
    fibers = Counter()
    regular = 0
    for raw in product(range(2), repeat=n):
        controls = []
        good = True
        for j in range(0, n, 4):
            x, y, u, v = raw[j:j+4]
            parity = (x*u) ^ (y*v)
            controls.extend((x, y, u ^ parity, v ^ parity))
            rank = len(canonical((1 ^ (3*x), 2 ^ (3*y))))
            assert (rank == 2) == (x == y)
            good &= rank == 2
        if sum(raw) <= 2:
            assert sum(controls) == sum(raw)
        fibers[tuple(controls)] += 1
        regular += good
    assert regular == 8**m
    rejected = 0
    for a in product(range(2), repeat=n):
        singular = sum(a[i] ^ a[i+1] for i in range(0, n, 4))
        assert fibers[a] in (0, unit(singular))
        if not singular:
            assert fibers[a] == 1
        if sum(a) <= 2:
            assert fibers[a] <= 4
            rejected += fibers[a]
    return regular, rejected


def graph_cuts():
    # Cycle on three vertices per side. Test all nonempty left languages
    # at all balanced cuts against their largest compatible right languages.
    edges = [(i, 3+j) for i in range(3) for j in (i, (i+1) % 3)]
    def controls(raw):
        a = raw
        for i, j in edges:
            if raw & unit(i):
                a &= ~unit(j)
        return a

    fibers = Counter(controls(raw) for raw in range(64))
    assert set(fibers) == {a for a in range(64)
                           if all(not (a & unit(i) and a & unit(j)) for i, j in edges)}
    total, maximum = 0, 0
    for first in combinations(range(6), 3):
        prefix = span([unit(i) for i in first])
        suffix = span([unit(i) for i in range(6) if i not in first])
        cross = [(i, j) for i, j in edges if (i in first) != (j in first)]
        assert cross
        for subset in range(1, unit(len(prefix))):
            a = [prefix[t] for t in indices(subset)]
            b = [v for v in suffix if all(u | v in fibers for u in a)]
            if not b:
                continue
            possible, weight = 0, 0
            for u in a:
                for v in b:
                    possible |= u | v
                    weight += fibers[u | v]
            assert all(not (possible & unit(i) and possible & unit(j)) for i, j in cross)
            assert weight <= 56  # one forced control has probability >= 1/8
            maximum = max(maximum, weight)
            total += 1
    # Also verify the actual width-one partial graph on this circuit.
    # Positions 1..3 are p, 4..6 are a, 7..9 are z. The readout tests
    # whether the three right controls are all one on the selected subgraph.
    stages, masks = [], [0]*3
    k = 0
    for i in range(3):
        group = []
        for j in (i, (i+1) % 3):
            group.append((unit(1+i), unit(4+j) ^ unit(7+j), masks[j]))
            masks[j] ^= unit(k)
            k += 1
        stages.append(([1+i], group))
    stages += [([4], []), ([5], [(unit(5), unit(4), 0)]),
               ([6], [(unit(6), 0, unit(k))]), ([7], []), ([8], []), ([9], [])]
    program = compile_maps(9, stages, [(unit(7+j), masks[j]) for j in range(3)],
                           (0, unit(k+1)))
    graph = [{((), letter): () for letter in ([0, 1] if 3 <= i < 6 else [0])}
             for i in range(9)]
    assert verify_and_search(program, (), graph) == (8, (0, 0, 0, 1, 1, 1, 0, 0, 0))
    return total, maximum


def field_product(a, b):
    # F_16 with modulus X^4 + X + 1.
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 19
    return value


def choice_checks():
    # One variable, K=2, m=12, five input bits. For each pair of data
    # differences compute the MINIMUM union of supports over all local
    # choices at once. Independent evaluations force the position.
    forms = []
    for point in range(12):
        def row(mask):
            return sum(dot(mask, (unit(i) & 15) ^ field_product(unit(i) >> 4, point))
                       << i for i in range(5))
        forms.extend(combinations([row(mask) for mask in range(1, 16)], 2))
    changes = [x for x in range(32) if x.bit_count() <= 2]
    witnesses = 0
    for f, g in forms:
        assert len(canonical((f, g))) == 2
        for anchor in range(32):
            assert any(dot(f, anchor ^ e) and dot(g, anchor ^ e) for e in changes)
            witnesses += 1
    least = len(forms)
    for u, v in combinations(range(1, 32), 2):
        mandatory = sum((dot(f, u) & dot(g, v)) ^ (dot(f, v) & dot(g, u))
                        for f, g in forms)
        least = min(least, mandatory)
    assert least * 16 > 3 * len(forms)
    # Select quadratic coefficient masks, even for an unused address.
    leaves = []
    for f, g in forms:
        poly = 0
        for i in indices(f):
            for j in indices(g):
                poly ^= unit(unit(i) | unit(j))
        leaves.append(poly)
    size = unit((len(forms) - 1).bit_length())
    layer = leaves + [0] * (size - len(forms))
    for address in range(size):
        selected_poly = layer
        for j in range(size.bit_length() - 1):
            t = (address >> j) & 1
            selected_poly = [a ^ (t * (a ^ b)) for a, b in
                             zip(selected_poly[::2], selected_poly[1::2])]
        poly, = selected_poly
        for u in range(32):
            actual = sum(u & term == term for term in indices(poly)) % 2
            wanted = 0
            if address < len(forms):
                f, g = forms[address]
                wanted = dot(f, u) & dot(g, u)
            assert actual == wanted
    return len(forms), least, witnesses


def small_splices():
    # Three repetitions of all three pairs on a two-bit symbol.
    # Enumerate even the choices that annihilate one whole direction.
    tested, worst = 0, 0
    for chosen in product((1, 2, 3), repeat=9):
        counts = Counter(apply(chosen, u) for u in range(4))
        for i in range(9):
            exterior = Counter()
            for word, count in counts.items():
                exterior[word & ~unit(i)] += count
            worst = max(worst, max(exterior.values()))
            tested += 1
    assert worst == 2
    return tested, worst



def interval_test():
    # A two-dimensional state checks a=b and d=e, leaving c free.
    # Matrix columns are b,c,d. A parity condition would be weaker.
    def accepts(a, b, c, d, e):
        state = unit(a)
        state = dot(state, unit(b))
        state = state << d
        return dot(state, unit(e))

    rows, data = [], []
    for a, e in product(range(2), repeat=2):
        row = 0
        for b, c, d in product(range(2), repeat=3):
            assert accepts(a, b, c, d, e) == ((a == b) and (d == e))
            if accepts(a, b, c, d, e):
                row |= unit(b + 2*c + 4*d)
                data.append((a,)*5 + (b, c, d) + (e,)*5)
        assert row.bit_count() == 2
        rows.append(row)
    for x, y, z in combinations(data, 3):
        assert sum(len(set(t)) > 1 for t in zip(x, y, z)) >= 5
    rank = len(canonical(rows))
    patterns = set(i for row in rows for i in indices(row))
    assert rank == 4 and len(patterns) == 2*rank
    return rank, len(patterns)


def tree_triples():
    # Four leaves over F_2^6. Label the root 0, children 1 and 2.
    # All leaf assignments with the prescribed values at the triple 0,1,2.
    prescribed = (0, 2, 0, 1)
    triples = (0, 1, 2)
    choices = []
    for label in prescribed:
        choices.append([(a, c) for a in range(64) for c in range(2)
                        if all(dot(a, v) ^ c == int(i == label)
                               for i, v in enumerate(triples))])
    assert [len(row) for row in choices] == [16]*4
    good, example = 0, None
    for leaves in product(*choices):
        if len(canonical(a for a, _ in leaves)) == 4:
            good += 1
            example = leaves
    assert good > 16**4 // 2

    def tree(mask):
        v = [((mask >> i) & 1) for i in range(4)]
        reports = []
        for i, j in [(0, 1), (2, 3), (4, 5)]:
            p, q = 1 ^ v[i], 1 ^ v[j]
            v.append(p & q)
            reports.extend([p, q, p ^ q])
        return v[4:], reports

    by_value = [sum((dot(a, v) ^ c) << i for i, (a, c) in enumerate(example))
                for v in range(64)]
    assert set(by_value) == set(range(16))
    runs = [tree(by_value[i]) for i in triples]
    assert [r[0] for r in runs] == [[0, 0, 1], [1, 0, 0], [0, 1, 0]]
    assert all(len(set(values)) == 2 for values in zip(*(r[1] for r in runs)))
    # The complete table is a linear readout of one translated indicator.
    table = [sum(unit(i) for i, v in enumerate(by_value) if tree(v)[0][j])
             for j in range(3)]
    for target in range(64):
        state = unit(0)
        for k in indices(target):
            state = sum(unit(i ^ unit(k)) for i in indices(state))
        assert [dot(a, state) for a in table] == tree(by_value[target])[0]
    return good, 16**4


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("Omitted control row and two free bits, maximum width:", omitted_and_free())
    print("3-by-3 matrices with column freedoms checked:", rank_checks())
    print("Shared parity, m=1..4, maximum widths:", [shared(m) for m in range(1, 5)])
    print("Chain, n=2..7, width 2, acceptances above weight two:",
          [chain(n, 2) for n in range(2, 8)])
    print("Groups, m=1..3, (regular inputs, all rejections):",
          [regular_groups(m) for m in range(1, 4)])
    print("Six-cycle, (rectangles checked, largest input count):", graph_cuts())
    print("Grid (pairs, minimum forced positions, private shifts):", choice_checks())
    print("Small code (choice/exterior tests, largest fiber):", small_splices())
    print("Interior matrix (rank, reported patterns):", interval_test())
    print("Four leaves (independent, prescribed affine lists):", tree_triples())
    print("All checks passed.")


if __name__ == "__main__":
    main()
