"""Finite checks for One equation beyond the triples. Python 3.10+.

Circuits and the algebraic steps are tested separately. The examples do not
instantiate the large fixed constants of the recursive encoder.
"""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product

from check_escape import insert, pack, parity, rank
from check_coordinates import ball, encode


# Pages 4-6. Two circuits with the same wire counts. With the last copy
# from position 4 we obtain OR, with the copy from 6 we obtain zero.
def logical(yes):
    size = 13  # two data bits, three controls, eight overrides
    gates = []

    def op(name, a, b=None):
        gates.append((name, a, b))
        return size+len(gates)-1

    a = op("and", op("and", 2, 3), 4)
    off = op("not", a)
    y = []
    data = [(0, None), (1, None), (0, 1), (0, 1),
            (2, 3), (4, None), (4, 5), (4 if yes else 6, None)]
    for i, (l, r) in enumerate(data):
        inputs = [0, 1] if i in (0, 1, 3) else y
        if r is None:
            w = op("copy", inputs[l])
        else:
            w = op("and" if i == 2 else "xor", inputs[l], inputs[r])
        c = op("and", a, 5+i)
        y.append(op("xor", w, c))
    op("and", off, y[-1])
    return size, gates, y


def run(net, inputs, prescribe=None):
    n, gates, y = net
    bits = [(inputs >> i) & 1 for i in range(n)]
    for kind, a, b in gates:
        if kind == "and":
            v = bits[a] & bits[b]
        elif kind == "xor":
            v = bits[a] ^ bits[b]
        else:
            v = bits[a] ^ (kind == "not")
        bits.append(v)
        if prescribe is not None and len(bits)+1 in y:
            # Just computed w_i. The next two wires are c_i and y_i.
            j = y.index(len(bits)+1)
            bits[5+j] = v ^ ((prescribe >> j) & 1)
    if prescribe is not None:
        assert pack(bits[i] for i in y) == prescribe
    return bits


def short_rows(net):
    n, _, y = net
    selected = set()
    for word in ball(2+len(y), 2):
        inp = (word & 3) | (7 << 2)
        row = run(net, inp, word >> 2)
        selected.add(pack(row[:n]))
    selected.update(w << 5 for w in ball(len(y), 1))
    selected.update(b << 2 for b in (1, 2, 4, 3, 7))
    return [run(net, i) for i in sorted(selected)]


def share_value(bit, masks, k):
    return masks | ((bit ^ parity(masks)) << (k-1))


def shared_rank(n, gates, rows, k):
    """Work in the free coordinates of W. Keep the actual k^2 products.

    For each outgoing first share retain one fresh mask as its coordinate.
    Unused mask directions preserving these sums are independent raw
    directions and leave every product unchanged.
    """
    pairs = [(a, b) for name, a, b in gates if name == "and"]
    assert len(set(tuple(sorted(p)) for p in pairs)) == len(pairs)
    terms = {"and": k*k, "copy": k, "xor": 2*k, "not": k+1}
    rest = (k-1)*sum(terms[name]-1 for name, _, _ in gates)
    masks = (k-1)*(n+len(gates))
    width = n+masks+len(pairs)*k*k
    directions = [0]+[1 << j for j in range(masks)]
    directions.extend((1 << ((k-1)*a+i)) | (1 << ((k-1)*b+j))
                      for a, b in pairs for i in range(k-1) for j in range(k-1))
    # Other pairs have zero second difference by disjoint mask supports.
    mult = [[sum(y << (k*i) for i in range(k) if x >> i & 1) for y in range(1 << k)]
            for x in range(1 << k)]
    span = {}
    readout = ((1 << (k*k))-1) << (width-k*k)
    for row in rows:
        inp = pack(row[:n])
        for r in directions:
            shares = [share_value(v, (r >> ((k-1)*i)) & ((1 << (k-1))-1), k)
                      for i, v in enumerate(row)]
            w = inp | (r << n)
            for i, (a, b) in enumerate(pairs):
                w |= mult[shares[a]][shares[b]] << (n+masks+k*k*i)
            assert parity(w & readout) == row[-1]
            insert(span, (w << 1) | 1)
    assert len(span) == width
    # The augmented rank equals the dimension of W, one below its
    # augmented dimension. Restore the unused directions on both sides.
    return len(span)+rest, width+1+rest


def check_rank():
    for yes in (False, True):
        net = logical(yes)
        n, gates, _ = net
        sample = short_rows(net)
        assert not any(row[-1] for row in sample)
        all_rows = [run(net, x) for x in range(1 << n)]
        for x, row in enumerate(all_rows):
            assert row[-1] == (yes and (x & 3) != 0 and (x >> 2) & 7 != 7)
        active = sum(row[-1] for row in all_rows)
        full = rank(1 | (pack(row) << 1) for row in all_rows)
        seen = rank(1 | (pack(row) << 1) for row in sample)
        expected = n+sum(name == "and" for name, _, _ in gates)
        assert seen == expected and full == expected+int(yes)
        low, high = shared_rank(n, gates, sample, 4)
        print(f"Logical: {len(sample)} failures, ranks {seen}/{full}, hits {active}/{1 << n}, "
              f"shared rank {low} vs free rank {high}")


def check_last_gate():
    # Keep one formal variable per free product and per row mask in W.
    # Record every last-gate projection. All previous coordinates have
    # zero difference and can be omitted from this check.
    k = 4
    cols = [0]*k
    probes = []
    for h in range(k*k):
        term = 1 << h
        probes.append(term)
        for j in range(k-1):
            mask = 1 << (k*k+(k-1)*h+j)
            probes.append(mask)
            term ^= mask
            probes.append(term)
            cols[j] ^= mask
            probes.append(cols[j])
        cols[-1] ^= term
        probes.append(cols[-1])
    p = encode((1 << k)-1, cols)
    assert p == (1 << (k*k))-1
    # For every observed set, adjoining p increases its rank iff p is
    # not the XOR of any subset. Enumerate the XORs through order three.
    checked = 0
    for j in range(1, k):
        for obs in combinations(probes, j):
            assert encode((1 << j)-1, obs) != p
            checked += 1
    print(f"Last gate: {checked} nonempty subsets through order three, no parity representation")


def check_code():
    # Simplex encoder of distance four. For each fixed old input,
    # even four coordinate projections of (x,z) are uniform.
    G = list(range(1, 8))
    assert min(sum(parity(a & v) for v in G) for a in range(1, 8)) == 4
    checks = 0
    for old in range(8):
        tape = [(old ^ encode(z, G)) | (z << 3) for z in range(128)]
        for mask in ball(10, 4):
            if mask:
                assert sum(parity(x & mask) for x in tape) == 64
                checks += 1
    print(f"Code: {checks} balanced input parities through order four")


EDGES = tuple(combinations(range(5), 2))


def giant(scope):
    adj = [set() for _ in range(5)]
    for i, (a, b) in enumerate(EDGES):
        if i not in scope:
            adj[a].add(b)
            adj[b].add(a)
    for start in range(5):
        comp = {start}
        while True:
            new = comp.union(*(adj[v] for v in comp))
            if new == comp:
                break
            comp = new
        if len(comp) >= 3:
            return comp
    raise AssertionError("no large component")


def add_word(x, y, q, sign=1):
    return tuple((u+sign*v) % q for u, v in zip(x, y))


def dot(x, y, q):
    return sum(u*v for u, v in zip(x, y)) % q


def charge(x, q):
    out = [0]*5
    for v, (i, j) in zip(x, EDGES):
        out[i] += v
        out[j] -= v
    return tuple(a % q for a in out)


def defects(q):
    # The root absorbs the unit at vertex zero. Enumerate independently
    # for each possible root, verifying that the true charge is absent.
    wanted = {tuple(((i == 0)-(i == r)) % q for i in range(5)): r for r in range(5)}
    by_root = [[] for _ in range(5)]
    for x in product(range(q), repeat=len(EDGES)):
        b = charge(x, q)
        assert b != (1, 0, 0, 0, 0)
        if b in wanted:
            by_root[wanted[b]].append(x)
    assert all(len(law) == q**6 for law in by_root)
    return by_root


def local_laws(q, by_root):
    laws = {}
    for size in range(5):
        for scope in combinations(range(len(EDGES)), size):
            comp = giant(scope)
            projection = None
            for r in sorted(comp):
                counts = Counter(tuple(x[i] for i in scope) for x in by_root[r])
                assert len(set(counts.values())) == 1
                assert projection is None or counts == projection
                projection = counts
            for k in range(size):
                narrow = scope[:k]+scope[k+1:]
                cnt = Counter()
                for x, v in projection.items():
                    cnt[x[:k]+x[k+1:]] += v
                assert cnt == laws[narrow]
            laws[scope] = projection
    for v in range(5):
        scope = tuple(i for i, edge in enumerate(EDGES) if v in edge)
        for word in laws[scope]:
            labels = [0]*len(EDGES)
            for i, x in zip(scope, word):
                labels[i] = x
            assert charge(labels, q)[v] == int(v == 0)
    return laws


def cut_phases(q):
    # All gradients, one representative potential per gradient.
    phases = {}
    for w in product(range(q), repeat=4):
        u = (0,)+w
        diff = tuple((u[i]-u[j]) % q for i, j in EDGES)
        scope = [i for i, v in enumerate(diff) if v]
        if len(scope) <= 6:
            values = {(u[0]-u[r]) % q for r in giant(scope)}
            assert len(values) == 1
            phases[diff] = values.pop()
    return phases


def check_edges(q):
    solutions = defects(q)
    laws = local_laws(q, solutions)
    phases = cut_phases(q)
    # Check every character through order four against the local laws.
    # An affine law gives zero or a single phase, counted exactly.
    n = len(EDGES)
    for scope, law in laws.items():
        for vals in product(range(1, q), repeat=len(scope)):
            vec = [0]*n
            for i, z in zip(scope, vals):
                vec[i] = z
            counts = Counter()
            for word, c in law.items():
                counts[dot(word, vals, q)] += c
            phase = phases.get(tuple(vec))
            if phase is None:
                assert all(counts[j] == q**5 for j in range(q))
            else:
                assert counts[phase] == q**6
    # Exact rank-one Gram blocks for characters of support at most two.
    # In K5 every set of up to six deleted edges leaves a component
    # larger than half, so triples of these supports are in range.
    words = []
    for scope in (s for s in laws if len(s) <= 2):
        for vals in product(range(1, q), repeat=len(scope)):
            v = [0]*n
            for i, a in zip(scope, vals):
                v[i] = a
            words.append(tuple(v))
    blocks = defaultdict(list)
    for v in words:
        # Subtract the gradient matching v on the star of vertex zero.
        u = (0,)+tuple(-v[i] for i in range(4))
        gradient = [(u[i]-u[j]) % q for i, j in EDGES]
        blocks[add_word(v, gradient, q, -1)].append(v)
    by_freq = {}
    for key, block in blocks.items():
        for v in block:
            by_freq[v] = key, phases[add_word(v, block[0], q, -1)]
    cross = shifted = 0
    for v, w in product(words, repeat=2):
        key1, phase1 = by_freq[v]
        key2, phase2 = by_freq[w]
        diff = add_word(w, v, q, -1)
        if key1 != key2:
            assert diff not in phases
        else:
            assert phases[diff] == (phase2-phase1) % q
            if v != w:
                cross += 1
                # Multiplication by a single-edge character preserves
                # each phase ratio. For each new scope test pointwise
                # on every solution with the defect outside the scope.
                for i in range(n):
                    for a in range(1, q):
                        z = tuple(a*int(i == j) for j in range(n))
                        p, r = add_word(v, z, q), add_word(w, z, q)
                        scope = [j for j in range(n) if v[j] or w[j] or j == i]
                        root = min(giant(scope))
                        assert all((dot(r, e, q)-dot(p, e, q)) % q == phases[diff]
                                   for e in solutions[root])
                        shifted += 1
    assert cross and shifted == cross*n*(q-1)
    print(f"Mod {q}: {len(laws)} scopes, {len(words)} characters, "
          f"{len(blocks)} Gram blocks, {cross} off-diagonal phases, {shifted} shifts")


def refute(rows, n, terminal, order, degree):
    """Page 14 over F_2, using p+1 as the terminal equation.

    Monomials are tuples with repetitions, sorted by total degree.
    Retain Boolean equations explicitly. Rows of a triangular basis
    below the degree cutoff span its intersection with that subspace.
    """
    assert rows and 1 <= degree and 0 < terminal < 1 << n
    mon = [w for d in range(degree+1) for w in combinations_with_replacement(range(n), d)]
    index = {v: i for i, v in enumerate(mon)}
    multiply = [[1 << index[tuple(sorted(v+(i,)))] for v in mon if len(v) < degree]
                for i in range(n)]
    basis, queue = {}, []

    def learn(poly):
        while poly:
            i = poly.bit_length()-1
            if i in basis:
                poly ^= basis[i]
            else:
                basis[i] = poly
                if len(mon[i]) < degree:
                    queue.append(poly)
                return

    if degree >= 2:
        for i in range(n):
            learn((1 << index[(i, i)]) | (1 << index[(i,)]))
    learn(1 | sum(1 << index[(i,)] for i in range(n) if terminal >> i & 1))

    # Boolean reduction never increases degree, so squarefree local
    # identities plus the multiples of Boolean equations suffice.
    for scope in combinations(range(n), min(order, n)):
        pivots = {}
        for j in range(min(degree, len(scope))+1):
            for term in combinations(scope, j):
                mask = sum(1 << i for i in term)
                col = pack(x & mask == mask for x in rows)
                poly = 1 << index[term]
                while col:
                    k = col.bit_length()-1
                    if k not in pivots:
                        pivots[k] = col, poly
                        break
                    v, f = pivots[k]
                    col, poly = col ^ v, poly ^ f
                else:
                    learn(poly)
    while queue and 0 not in basis:
        poly = queue.pop()
        for lift in multiply:
            learn(encode(poly, lift))
    return 0 in basis


def check_closure():
    # The seven columns x,y,z,xy,xz,w=1+y+z,xw have only two
    # independent affine identities, one of support 3 and one of 4.
    rows = []
    for x, y, z in product(range(2), repeat=3):
        w = 1 ^ y ^ z
        rows.append(pack([x, y, z, x*y, x*z, w, x*w]))
    p = pack([1, 0, 0, 1, 1, 0, 1])
    assert rank((r << 1) | 1 for r in rows) == 6
    assert all(not parity(x & p) for x in rows)
    assert not refute(rows, 7, p, 3, 1)
    assert refute(rows, 7, p, 3, 2)

    # Exhaust the closure question without assuming a gate order or
    # sampling promise. The direct evaluator uses only triple support.
    failures = [x for x in range(16) if not parity(x)]
    hits = 0
    for s in range(1, 1 << len(failures)):
        rows = [x for j, x in enumerate(failures) if s >> j & 1]
        triples = [a for a in range(16) if a.bit_count() == 3]
        exists = any(parity(x) and all(any(not (x ^ r) & a for r in rows)
                                       for a in triples) for x in range(16))
        assert refute(rows, 4, 15, 3, 4) != exists
        hits += exists
    print(f"Degree closure: seven-column parity needs degree two, {hits}/255 tables admit odd parity")


if __name__ == "__main__":
    check_rank()
    check_last_gate()
    check_code()
    check_edges(2)
    check_edges(3)
    check_closure()
