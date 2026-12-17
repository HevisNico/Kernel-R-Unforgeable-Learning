"""Find one affine restriction making every wire quadratic over F_2.

A circuit is a list of (left, right, table) triples. Inputs are numbered
1..n and successive gates n+1, n+2, ... . Table bit 2*a+b gives the
value on (a,b), so AND is 8 and XOR is 6. The result uses integer bit
vectors, with input 1 in the least significant bit.

The elimination follows Mishra and Santhanam, ECCC TR26-260, revision 1,
Sections 2-4, with a different rule for unused gates. See the description of
the remaining variables and the proof in history.tex.
"""

from collections import Counter


def evaluate(n, circuit, tape):
    """Return all inputs and gates in order, as one integer."""
    values = tape
    for i, (x, y, table) in enumerate(circuit, n):
        a = (values >> (x - 1)) & 1
        b = (values >> (y - 1)) & 1
        values |= ((table >> (2*a + b)) & 1) << i
    return values


def indices(row):
    """Positions of coefficients in an affine form. Bit zero is its constant."""
    while row:
        bit = row & -row
        yield bit.bit_length() - 1
        row ^= bit


def lit_form(lit):
    return lit if lit < 2 else (1 << (lit >> 1)) | (lit & 1)


def apply(table, a, b):
    return (table >> (2*a + b)) & 1


class History:
    def __init__(self, n, circuit):
        self.free = set(range(1, n+1))
        self.aux = set()
        self.image = [1 << x for x in range(1, n+1)]
        self.eq = {}
        self.gates = {}
        self.pair = {}
        self.events = Counter()
        for i, (x, y, table) in enumerate(circuit, n+1):
            if not (1 <= x < i and 1 <= y < i and 0 <= table < 16):
                raise ValueError("Invalid binary gate")
            # A literal is twice the name plus a possible complement.
            self.gates[i] = (2*x, 2*y, table)

    def children(self, x):
        return ([("e", j) for j, form in self.eq.items() if form >> x & 1]
                + [("g", j) for j, (a, b, _) in self.gates.items()
                   if x in (a >> 1, b >> 1)])

    def metrics(self):
        p = len(self.pair) // 2
        a = len(self.free) - p
        live = sum(bool(self.children(x)) for x in self.free - self.pair.keys())
        s = len(self.eq) + len(self.gates)
        return a, s + 4*p + 6*live, len(self.free) + s

    def solve(self):
        """Solve all auxiliary names in terms of the free parameters."""
        rows = list(self.eq.values())
        aux = sorted(self.aux)
        assert len(aux) == len(rows)
        for i, x in enumerate(aux):
            pivot = next(j for j in range(i, len(rows)) if rows[j] >> x & 1)
            rows[i], rows[pivot] = rows[pivot], rows[i]
            for j in range(len(rows)):
                if j != i and rows[j] >> x & 1:
                    rows[j] ^= rows[i]
        return {x: row ^ (1 << x) for x, row in zip(aux, rows)}

    def rewrite_image(self, x, form):
        self.image = [v ^ (1 << x) ^ form if v >> x & 1 else v for v in self.image]

    def exchange(self, x, v, form):
        assert x in self.free and x not in self.pair and form >> x & 1
        self.rewrite_image(x, form ^ (1 << x) ^ (1 << v))
        self.free.remove(x)
        self.free.add(v)
        self.aux.remove(v)
        self.aux.add(x)
        self.events["exchange"] += 1

    def redirect(self, x, new):
        """Replace name x by a signed literal or a constant."""
        for j, row in self.eq.items():
            if row >> x & 1:
                self.eq[j] = row ^ (1 << x) ^ lit_form(new)
        for j, (a, b, table) in self.gates.items():
            if a >> 1 == x:
                a = new ^ (a & 1)
            if b >> 1 == x:
                b = new ^ (b & 1)
            self.gates[j] = a, b, table

    def restrict(self, x, lit):
        # If paired, this is a line contained in the three allowed points.
        if x in self.pair:
            y, _ = self.pair.pop(x)
            del self.pair[y]
        self.free.remove(x)
        self.rewrite_image(x, lit_form(lit))
        self.redirect(x, lit)

    def delete_equation(self, j):
        row = self.eq.pop(j)
        assert (row >> 1).bit_count() <= 2
        v = next(i for i in indices(row) if i in self.aux)
        self.aux.remove(v)
        row ^= 1 << v
        other = (row >> 1).bit_length()
        self.redirect(v, 2*other + (row & 1))

    def remove_gate(self, j, lit):
        del self.gates[j]
        self.redirect(j, lit)

    def simplify(self, j, forms):
        """Eliminate constants, unary gates and dependent affine arguments."""
        a, b, table = self.gates[j]
        x, y = a >> 1, b >> 1
        fa = forms.get(x, 1 << x if x else 0) ^ (a & 1)
        fb = forms.get(y, 1 << y if y else 0) ^ (b & 1)
        # Non-affine parents are distinct formal symbols until simplified.
        choices = [(u, v) for u in (0, 1) for v in (0, 1)
                   if (fa > 1 or u == fa) and (fb > 1 or v == fb)
                   and ((fa ^ fb) > 1 or (u ^ v) == (fa ^ fb))]
        assert choices
        for lit, values in ((0, [0 for _ in choices]), (a, [u for u, _ in choices]),
                            (b, [v for _, v in choices])):
            signs = {value ^ apply(table, u, v)
                     for value, (u, v) in zip(values, choices)}
            if len(signs) == 1:
                self.remove_gate(j, lit ^ signs.pop())
                return True
        return False

    def delete_child(self, label):
        kind, j = label
        if kind == "e":
            self.delete_equation(j)
        else:
            assert self.simplify(j, self.solve())

    def normalize_one(self):
        for j, row in self.eq.items():
            if (row >> 1).bit_count() <= 2:
                self.delete_equation(j)
                return "short"
        forms = self.solve()
        first = None
        for j, (a, b, table) in self.gates.items():
            if self.simplify(j, forms):
                return "unary"
            x, y = a >> 1, b >> 1
            if x in self.gates or y in self.gates:
                continue
            if table in (6, 9):
                self.eq[j] = (1 << j) ^ lit_form(a) ^ lit_form(b) ^ (table & 1)
                self.aux.add(j)
                del self.gates[j]
                return "affine"
            if not self.children(j):
                # The actual value here is quadratic in the current parameters.
                # It will be computed in the original circuit on the final flat.
                del self.gates[j]
                return "retire"
            if first is None:
                first = j
        return first

    def clean_pair(self):
        for p in sorted(self.pair):
            r, zp = self.pair[p]
            kids = self.children(p)
            if not kids:
                self.restrict(r, self.pair[r][1])
                return "unused paired"
            if len(kids) >= 2:
                self.restrict(p, zp)
                for child in kids[:2]:
                    self.delete_child(child)
                return "busy paired"
        for p in sorted(self.pair):
            r, zp = self.pair[p]
            hp, hr = self.children(p)[0], self.children(r)[0]
            if hp != hr:
                continue
            zr = self.pair[r][1]
            kind, j = hp
            # On the three-point domain, some two points give the same bit.
            # For an equation, the line p xor r = constant suffices.
            lit = 2*r + (1 ^ zp ^ zr)
            if kind == "g":
                a, b, table = self.gates[j]

                def value(u, v):
                    assignment = {p: u, r: v}
                    return apply(table, assignment[a >> 1] ^ (a & 1),
                                 assignment[b >> 1] ^ (b & 1))

                if value(zp, zr) == value(zp, zr ^ 1):
                    self.restrict(p, zp)
                elif value(zp, zr) == value(zp ^ 1, zr):
                    self.restrict(r, zr)
                else:
                    self.restrict(p, lit)
            else:
                self.restrict(p, lit)
            self.delete_child(hp)
            return "shared child"
        for p in sorted(self.pair):
            r, _ = self.pair[p]
            kind, j = self.children(p)[0]
            if kind != "e":
                continue
            hr = self.children(r)[0]
            self.restrict(r, self.pair[r][1])
            self.delete_child(hr)
            if (self.eq[j] >> 1).bit_count() <= 2:
                self.delete_equation(j)
            else:
                forms = self.solve()
                v = next(i for i, value in forms.items() if value >> p & 1)
                self.exchange(p, v, forms[v])
                self.aux.remove(p)
                del self.eq[j]
            return "paired equation"
        return None

    def product(self, j):
        a, b, table = self.gates[j]
        x, y = a >> 1, b >> 1
        for v in (x, y):
            if v in self.aux:
                form = self.solve()[v]
                name = next(i for i in indices(form) if i in self.free and i not in (x, y))
                self.exchange(name, v, form)
        assert x != y and x in self.free and y in self.free
        # The gate equals (x xor zx)(y xor zy) xor c.
        exceptional = next(i for i in range(4)
                           if (table >> i & 1) == int(table.bit_count() == 1))
        zx = 1 ^ (exceptional >> 1) ^ (a & 1)
        zy = 1 ^ (exceptional & 1) ^ (b & 1)
        c = int(table.bit_count() == 3)
        if x not in self.pair and y not in self.pair:
            child = self.children(j)[0]
            self.pair[x], self.pair[y] = (y, zx), (x, zy)
            self.remove_gate(j, c)
            self.delete_child(child)
            return "new pair"
        if y not in self.pair:
            x, y, zx = y, x, zy
        partners = [self.pair[v][0] for v in (x, y) if v in self.pair]
        other = self.children(partners[0])[0]
        for r in partners:
            self.restrict(r, self.pair[r][1])
        self.restrict(x, zx)
        self.remove_gate(j, c)
        self.delete_child(other)
        return "product with " + str(len(partners)) + " paired"

    def run(self):
        n = len(self.free)
        initial_a, initial_w, _ = self.metrics()
        while self.gates or self.eq:
            a, w, size = self.metrics()
            step = self.normalize_one()
            if isinstance(step, str):
                # Moving an affine gate into the equations is size neutral.
                self.events[step] += 1
                aa, ww, ss = self.metrics()
                assert aa == a and ww <= w and (ss < size or step == "affine")
                continue
            if not self.gates:
                break
            kind = self.clean_pair()
            if not kind:
                assert step is not None
                kind = self.product(step)
            self.events[kind] += 1
            aa, ww, ss = self.metrics()
            assert aa in (a-1, a) and ww-w <= 10*(aa-a) and ss < size
        # The remaining outputs in the active system are affine.
        for x in sorted(self.pair.copy()):
            if x in self.pair:
                self.restrict(x, self.pair[x][1])
        assert len(self.free) == self.metrics()[0] >= initial_a - initial_w // 10
        columns = [sum(1 << i for i in range(n) if self.image[i] >> k & 1)
                   for k in [0] + sorted(self.free)]
        return columns[0], columns[1:]


def quadratic_flat(n, circuit):
    """Return a base point and independent directions for the entire history."""
    return History(n, circuit).run()


def certificate_list(n, circuit, h, r):
    """Yield the tapes from page 18 for integer exception exponent h.

    On yes instances each accepting tape must have a degree-r polynomial
    certificate in the circuit history. The caller checks actual acceptance.
    If the dimension is too small, raise ValueError instead of deciding no.
    """
    from itertools import combinations

    if not (0 <= h < n and r >= 0):
        raise ValueError("Expected 0 <= h < n and nonnegative degree")
    base, basis = quadratic_flat(n, circuit)
    if len(basis) <= h:
        raise ValueError("Insufficient dimension for the certificate list")
    for size in range(min(2*r, h+1) + 1):
        for chosen in combinations(basis[:h+1], size):
            point = base
            for v in chosen:
                point ^= v
            yield point
