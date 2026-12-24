"""Finite checks for One cut in a regular host. Python 3.10+, standard library."""
from collections import Counter, defaultdict
from itertools import permutations, product
from math import isqrt


def cycle(*points):
    x = list(range(5))
    for a, b in zip(points, points[1:]+points[:1]):
        x[a] = b
    return tuple(x)


E = tuple(range(5))
G = [v for v in permutations(E)
     if sum(v[i] > v[j] for i in E for j in E if i < j) % 2 == 0]
assert len(G) == 60
mul = {(x, y): tuple(x[i] for i in y) for x in G for y in G}
inv = {x: tuple(x.index(i) for i in E) for x in G}


def times(*args):
    v = E
    for g in args:
        v = mul[v, g]
    return v


a = cycle(2, 3, 4)
c = cycle(0, 1, 2)
d = (1, 0, 3, 2, 4)
y = (0, 2, 1, 4, 3)
five = cycle(0, 1, 2, 3, 4)
read = times(inv[a], inv[y], a, y)
bools = (E, a)


def conj(t):
    return {times(inv[p], t, p): p for p in G}


ca, cd = conj(a), conj(d)
factors = {times(u, v): (u, v) for u, v in product(cd, ca)}


def word(x):
    return times(x[0], c, x[1], c, x[2])


def group_checks():
    assert [v for v in G if all(mul[v, g] == mul[g, v] for g in (c, five))] == [E]
    assert set(bools) == {v for v in G if mul[v, a] == mul[a, v] and mul[a, v] in ca}
    assert read in cd and a not in (E, read)
    assert set(factors) == set(G)-{E}
    triples = list(product(bools, repeat=3))
    assert len(set(map(word, triples))) == 8
    for x, banned in product(triples, repeat=2):
        residue = times(inv[times(x[0], c, x[1], c)], word(banned), inv[x[2]])
        assert (residue in factors) == (x != banned)
    print("A5 elements, clause pattern pairs, attainable residues", len(G), 64, len(factors))


class Lines:
    def __init__(self):
        self.val = []
        self.rows = []
        self.common = set()

    def var(self, value=E):
        self.val.append(value)
        return len(self.val)-1

    def add(self, side, triple, target=E, special=False):
        self.rows.append((side, tuple(triple), target, special))

    def holds(self, row):
        return times(*(self.val[i] for i in row[1])) == row[2]

    def central(self, side, v, g):
        vp = self.var(mul[g, self.val[v]])
        p, q, r, s = self.var(), self.var(inv[self.val[v]]), self.var(), self.var(inv[self.val[v]])
        self.add(side, (v, p, q))
        self.add(side, (vp, p, q), g)
        self.add(side, (r, s, v))
        self.add(side, (r, s, vp), g)
        return vp

    def identity(self, side):
        e = self.var()
        self.central(side, e, c)
        self.central(side, e, five)
        return e

    def conjugation(self, side, x, z, g, witnesses):
        p = witnesses[times(self.val[z], inv[self.val[x]])]
        u = self.var(p)
        v = self.var(times(inv[self.val[x]], inv[p]))
        self.add(side, (u, x, v))
        self.add(side, (u, z, v), g)

    def boolean(self, side, value):
        v = self.var(value)
        vp = self.central(side, v, a)
        self.conjugation(side, self.identity(side), vp, a, ca)
        return v

    def join(self, side, v, h):
        p, q = self.var(), self.var(inv[self.val[v]])
        self.add(side, (v, p, q))
        self.add(side, (h, p, q))

    def exclude(self, side, wires, banned):
        v1, v2, v3 = wires
        x1, x2, x3 = (self.val[t] for t in wires)
        k = word(banned)
        p, q = self.var(), self.var(times(inv[c], inv[x2]))
        y2 = self.var(times(c, x2, c))
        s = self.var(times(inv[times(x1, self.val[y2])], k))
        self.add(side, (p, q, v2), inv[c])
        self.add(side, (y2, p, q), c)
        self.add(side, (v1, y2, s), k)
        delta = times(self.val[s], inv[x3])
        # Fill the rejected pattern with a dummy assignment. Its lines
        # are checked to fail. Impossibility follows from group_checks.
        if delta not in factors:
            b = self.var()
            for u, v, t in [(v3, b, a), (b, s, d)]:
                p0, q0 = self.var(), self.var()
                self.add(side, (p0, u, q0))
                self.add(side, (p0, v, q0), t)
        else:
            _, nu = factors[delta]
            b = self.var(mul[nu, x3])
            self.conjugation(side, v3, b, a, ca)
            self.conjugation(side, b, s, d, cd)


def example(bit, enabled):
    # The left verifier requires bit=1, the right verifier bit=0.
    h = Lines()
    x, z = bools[bit], bools[enabled]
    hx, hz = h.var(x), h.var(z)
    h.common.update([hx, hz])
    for side in (1, 0):
        v, w = h.boolean(side, x), h.boolean(side, z)
        h.join(side, v, hx)
        h.join(side, w, hz)
        wrong = bools[1-side]
        h.exclude(side, (w, v, v), (a, wrong, wrong))
        if side == 1:
            yy, e = h.var(y), h.identity(side)
            p, q = h.var(), h.var()
            h.add(side, (e, p, q))
            h.add(side, (yy, p, q), y)
            r = h.var(times(inv[z], inv[y]))
            h.add(side, (r, yy, w))
            h.add(side, (r, w, yy), read, True)
    return h


def balance(old):
    h = Lines()
    marks = {v: h.var(old.val[v]) for v in sorted(old.common)}
    h.common.update(marks.values())
    copies = defaultdict(list)
    for side, triple, target, special in old.rows:
        row = []
        for v in triple:
            if v in marks:
                row.append(marks[v])
            else:
                u = h.var(old.val[v])
                copies[side, v].append(u)
                row.append(u)
        h.add(side, row, target, special)
    for (side, v), names in copies.items():
        for i in range(1, len(names)):
            p, q = h.var(), h.var(inv[old.val[v]])
            for u in (names[i], names[(i-1)//2]):
                h.add(side, (u, p, q))
    return h


def expand(h):
    q = max(3, isqrt(len(h.rows)-1)+1)
    while len(h.rows) < q*q:
        h.add(len(h.rows) % 2, [h.var(), h.var(), h.var()])
    base = [(side, next(v for v in triple if v not in h.common))
            for side, triple, _, _ in h.rows]
    for x, y0 in product(range(q), repeat=2):
        i = x*q+y0
        for u, v in ((x+2*y0, y0), (x+2*y0+1, y0), (x, y0+2*x), (x, y0+2*x+1)):
            j = (u % q)*q+(v % q)
            if i == j:
                continue
            edge = h.var()
            if base[i][0] != base[j][0]:
                h.common.add(edge)
            for k in (i, j):
                side, name = base[k]
                h.add(side, (name, edge, h.var(inv[h.val[name]])))
    return h


def regularize(old):
    h = Lines()
    terminals = {v: (h.var(old.val[v]), h.var(old.val[v])) for v in sorted(old.common)}
    h.common.update(u for pair in terminals.values() for u in pair)
    classes = defaultdict(list)
    for side, triple, target, special in old.rows:
        for copy in range(4):
            row = []
            for v in triple:
                if v in terminals:
                    row.append(terminals[v][copy//2])
                else:
                    name = h.var(old.val[v])
                    row.append(name)
                    classes[side, v].append(name)
            if special and copy:
                row[1], row[2] = row[2], row[1]
                h.add(side, row)
            else:
                h.add(side, row, target, special)
    for (side, v), names in classes.items():
        assert len(names) % 4 == 0 and 4 <= len(names) <= 144
        for offset in range(3):
            rotated = names[offset:]+names[:offset]
            for i in range(0, len(names), 4):
                p, q = h.var(), h.var(inv[old.val[v]])
                for o in rotated[i:i+4]:
                    h.add(side, (o, p, q))
    L, t = len(old.rows), len(old.common)
    assert len(h.rows) == 40*L-24*t
    assert len(h.val) == 30*L-18*t
    return h


def audit(h):
    degrees = [Counter(), Counter()]
    seen = set()
    roots = list(range(len(h.val)))

    def root(i):
        while i != roots[i]:
            roots[i] = roots[roots[i]]
            i = roots[i]
        return i

    for side, triple, _, _ in h.rows:
        key = tuple(sorted(triple))
        assert key[0] < key[1] < key[2] and key not in seen
        seen.add(key)
        degrees[side].update(triple)
        v, w, z = triple
        roots[root(v)] = root(w)
        roots[root(z)] = root(w)
    assert len({root(v) for v in range(len(h.val))}) == 1
    assert set(degrees[0]) & set(degrees[1]) == h.common
    assert all(degrees[0][v] == degrees[1][v] == 2 for v in h.common)
    assert set((degrees[0]+degrees[1]).values()) == {4}
    assert sum(row[-1] for row in h.rows) == 1


def terminal_checks():
    ref = None
    displays = {}
    for bit, enabled in product(range(2), repeat=2):
        h = regularize(expand(balance(example(bit, enabled))))
        if ref is None:
            ref = h.rows
            audit(h)
            print("Example variables, lines, boundary", len(h.val), len(h.rows), len(h.common))
        assert h.rows == ref
        bad = [row for row in h.rows if not h.holds(row)]
        if enabled:
            assert bad and all(row[0] != bit and not row[3] for row in bad)
            displays[bit] = {v: h.val[v] for v in h.common}
        else:
            assert len(bad) == 1 and bad[0][3]
        # Reconstruct the union of an actual packing at every group of
        # ports, on the state for the left and its complement for the right.
        if enabled:
            full = (1 << len(G))-1
            single = {g: 1 << i for i, g in enumerate(G)}
            for side, triple, _, _ in h.rows:
                for v in triple:
                    mark = single[h.val[v]]
                    displayed = (mark if v in h.common else full) if side else 0
                    wanted = displayed if bit else full ^ displayed
                    line_lesson = mark if side == bit else 0
                    use_var = (not bit) if v in h.common else (side == bit)
                    var_lesson = full ^ mark if use_var else 0
                    assert not (line_lesson & var_lesson)
                    assert (line_lesson | var_lesson) == wanted
    assert sum(displays[0][v] != displays[1][v] for v in displays[0]) == 2
    print("Fixed ordered host, both side witnesses, both deletion witnesses passed")


def local_checks():
    # Exhaust all patterns on a single degree-four variable, alphabet 3.
    # Only emptiness, singleton, one missing value and fullness are used.
    q = 3
    all_values = (1 << q)-1

    def test(groups, sides):
        return (all(x.bit_count() <= side for x, side in zip(groups, sides))
                or any(all(x == all_values ^ (1 << g) or (side and x == all_values)
                           for x, side in zip(groups, sides)) for g in range(q)))

    count = 0
    for sides in product(range(2), repeat=4):
        for groups in product(range(1 << q), repeat=4):
            if not test(groups, sides):
                continue
            if not test([x ^ all_values for x in groups], [1-s for s in sides]):
                continue
            patterns = set()
            for g in range(q):
                patterns.add(tuple((1 << g) if s else 0 for s in sides))
                patterns.add(tuple(all_values if s else all_values ^ (1 << g) for s in sides))
            assert groups in patterns
            count += 1
    print("Local patterns tested, passing both", 16*8**4, count)
    # For every possible matrix of tags check both induction cases.
    for mask in range(65536):
        f = lambda i, j: (mask >> (4*i+j)) & 1
        val = any(all(f(i, j) for j in range(4)) for i in range(4))
        if any(all(not f(i, j) for i in range(4)) for j in range(4)):
            assert not val
        if any(all(f(i, j) for j in range(4)) for i in range(4)):
            assert val
    print("Inference tables checked", 65536)


def reference_pair():
    """Complete small promise. Two contradictory lines on the same
    triple over Z/3. Here we test interpolation, without regularization.
    """
    vals = range(3)
    triples = list(product(vals, repeat=3))
    allowed = [[t for t in triples if sum(t) % 3 == side] for side in range(2)]
    # An assignment to each line and each variable, or no such lesson.
    lived = set()
    for variables in product([None, 0, 1, 2], repeat=3):
        for left, right in product([None]+allowed[0], [None]+allowed[1]):
            bits = 0
            good = True
            for j, t in enumerate((left, right)):
                if t is not None:
                    bits |= 1 << (18+j)
                for i, g in enumerate(variables):
                    if t is not None and g is not None and t[i] != g:
                        good = False
                    var = 0 if g is None else 7 ^ (1 << g)
                    con = 0 if t is None else 1 << t[i]
                    bits |= (var | con) << (9*j+3*i)
            if good:
                lived.add(bits)
    full = (1 << 20)-1  # Use one bit for the two identical controls.

    def test(bits):
        sides = [(bits >> (18+j)) & 1 for j in range(2)]
        for i in range(3):
            values = [(bits >> (9*j+3*i)) & 7 for j in range(2)]
            if all(x.bit_count() <= side for x, side in zip(values, sides)):
                continue
            if not any(all(x == (7 ^ (1 << g)) or (side and x == 7)
                           for x, side in zip(values, sides)) for g in vals):
                return False
        return True

    def interpolant(bits):
        if not test(bits):
            return False
        if not test(bits ^ full):
            return True
        on_left = [(bits >> (18+j)) & 1 for j in range(2)]
        if on_left[0] == on_left[1]:
            candidates = triples
        else:
            j = on_left.index(1)
            g = []
            for i in range(3):
                x = (bits >> (9*j+3*i)) & 7
                if x == 7:
                    x = ((bits >> (9*(1-j)+3*i)) & 7) ^ 7
                assert x.bit_count() == 1
                g.append(x.bit_length()-1)
            candidates = [tuple(g)]
        tags = [not on_left[next(i for i in (0, 1) if t not in allowed[i])]
                for t in candidates]
        return any(tags) if all(on_left) else all(tags)

    assert all(interpolant(w) and not interpolant(full ^ w) for w in lived)
    assert not lived.intersection({w ^ full for w in lived})
    print("Small full promise, states classified", 2*len(lived))


if __name__ == "__main__":
    group_checks()
    terminal_checks()
    local_checks()
    reference_pair()
    print("All finite checks passed.")
