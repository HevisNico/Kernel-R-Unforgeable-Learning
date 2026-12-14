"""Boolean variant of the finite-relation construction. Only public rows reach the selector."""

from itertools import product

from tables import Tables


def add_clause(t, keys, clause):
    if len(keys) != 3 or len(set(keys)) != 3:
        raise ValueError('Three distinct variables required')
    t.relation(keys, (v for v in product((0, 1), repeat=3)
                      if any(b == (lit > 0) for b, lit in zip(v, clause))))


def add_block(t, keys, clauses):
    for key in keys:
        t.domain(key, 2)
    for clause in clauses:
        if not all(1 <= abs(i) <= len(keys) for i in clause):
            raise ValueError('Invalid clause index')
        add_clause(t, tuple(keys[abs(i)-1] for i in clause), clause)


def compile_boolean(n, source, size, block):
    """Use column 1 of a fresh Boolean block as the toggle at each occurrence."""
    t = Tables()
    for i in range(1, n+1):
        t.domain(i, 2)
    for j, clause in enumerate(source):
        if len(clause) != 3 or len(set(map(abs, clause))) != 3:
            raise ValueError('Use three distinct variables per clause')
        local = []
        for pos, literal in enumerate(clause):
            y = ('occ', j, pos)
            local.append(y)
            t.domain(y, 2)
            fields = [('block', j, pos, i) for i in range(size)]
            add_block(t, fields, block)
            t.relation((abs(literal), y, fields[0]),
                       ((x, x ^ w, w) for x, w in product((0, 1), repeat=2)))
        add_clause(t, tuple(local), clause)
    return t


def example():
    """A fixed linear triple system on the nonzero five-bit words.

    One octal digit per triple in lexicographic order. Bit k negates literal k.
    These signs are fixture data. The check independently counts their models.
    """
    signs = ('424463671252271275411345411353615375275553421157435232272156143411672217146174'
             '56472653572724645745344466673135144156327221623162317223471117127622214417546')
    supports = [(i, j, i ^ j) for i in range(1, 32) for j in range(i+1, 32) if i ^ j > j]
    return [tuple(-v if int(mask) & (1 << k) else v for k, v in enumerate(row))
            for row, mask in zip(supports, signs, strict=True)]
