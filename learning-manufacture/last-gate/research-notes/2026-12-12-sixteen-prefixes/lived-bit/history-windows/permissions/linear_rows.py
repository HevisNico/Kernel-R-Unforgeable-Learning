"""Static CNF layout of the linear alternatives. Build clauses independently of solving."""
from itertools import product
from parity import Family


class Maker:
    def __init__(self):
        self.n = 0
        self.values = [0]
        self.parity_gates = []

    def fresh(self):
        self.n += 1
        self.values.append(0)
        return self.n

    def group(self, length):
        return [self.fresh() for _ in range(length)]

    def parity(self, bits, value, clauses):
        """Constrain XOR(bits) to value, with linear-size chains."""
        bits = list(bits)
        if not bits:
            if value:
                clauses.append(())
            return
        a = bits[0]
        for b in bits[1:]:
            z = self.fresh()
            self.parity_gates.append((a, b, z))
            for u, v in product((0, 1), repeat=2):
                clauses.append((-a if u else a, -b if v else b, z if u ^ v else -z))
            a = z
        clauses.append((a if value else -a,))

    def put(self, ids, word):
        for i, v in enumerate(ids):
            self.values[v] = (word >> i) & 1

    def finish_word(self):
        for a, b, c in self.parity_gates:
            self.values[c] = self.values[a] ^ self.values[b]
        return tuple(self.values[1:])


def block_layout(f, maker, bans):
    p, q, dummy = (maker.group(f.n) for _ in range(3))
    tag = maker.fresh()
    coeff = maker.group(len(f.basis))
    yes, no = [], []
    for i, v in enumerate(p):
        terms = [v] + ([tag] if f.top >> i & 1 else [])
        terms += [a for a, h in zip(coeff, f.basis, strict=True) if h >> i & 1]
        maker.parity(terms, 0, yes)
        yes.append((-(v if bans >> i & 1 else dummy[i]),))
        no.append((-(dummy[i] if bans >> i & 1 else q[i]),))
    for h in f.basis+[f.top]:
        maker.parity((v for i, v in enumerate(q) if h >> i & 1), int(h == f.top), no)
    return dict(p=p, q=q, dummy=dummy, tag=tag, coeff=coeff, yes=yes, no=no)


def compile_cells(f, groups):
    """Slot zero asks for every blocker. Slot j asks for the first group with a path."""
    assert len(groups) == 8 and all(len(g) == len(groups[0]) > 0 for g in groups)
    maker = Maker()
    wiring = [[block_layout(f, maker, d) for d in group] for group in groups]
    common = [(-z,) for line in wiring for item in line for z in item['dummy']]
    zero_p = [(-v,) for line in wiring for item in line for v in item['p']]
    prior, positive = [], []
    for line in wiring:
        yes = [tuple(item['tag'] for item in line)] + [row for item in line for row in item['yes']]
        positive.append(tuple(common+prior+yes))
        prior.extend(row for item in line for row in item['no'])
    return [tuple(common+prior+zero_p)]+positive, maker, wiring


def coordinates(f, path):
    """Recover low-degree coefficients of a path from its truth table."""
    a = [((path ^ f.top) >> i) & 1 for i in range(f.n)]
    for j in range(f.dim):
        for i in range(f.n):
            if i >> j & 1:
                a[i] ^= a[i ^ (1 << j)]
    from parity import subset_masks
    return sum(a[i] << j for j, i in enumerate(subset_masks(f.dim, f.half-1)))


def witness(f, groups, maker, wiring):
    for j, (line, group) in enumerate(zip(wiring, groups, strict=True), 1):
        for item, bans in zip(line, group, strict=True):
            kind, w = f.solve(bans)
            if kind == 'path':
                maker.values[item['tag']] = 1
                maker.put(item['p'], w)
                maker.put(item['coeff'], coordinates(f, w))
                return j, maker.finish_word()
            maker.put(item['q'], w)
    return 0, maker.finish_word()
