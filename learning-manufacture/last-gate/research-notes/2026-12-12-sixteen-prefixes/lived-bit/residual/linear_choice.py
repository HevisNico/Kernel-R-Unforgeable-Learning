"""Partial safe deletion using a public linear invariant. No SAT solver or compiler data."""

from itertools import combinations


def rows(record):
    """IDs start at one. Keep all original ports, including those emptied by deletion."""
    incident = {p: [] for p in record.ports}
    for i, lesson in enumerate(record.order[:-1], 1):
        for p in lesson:
            incident[p].append(i)
    return list(incident.values())


def add_scaled(a, b, scale, prime):
    for i, v in b.items():
        new = (a.get(i, 0) + v * scale) % prime
        if new:
            a[i] = new
        else:
            a.pop(i, None)


def reduce_equations(equations, prime):
    """Sparse triangular elimination. A nonzero constant alone means inconsistency."""
    pivots = {}
    for eq in equations:
        while eq:
            i = max(eq)
            if not i:
                return None
            if i not in pivots:
                factor = pow(eq.pop(i), -1, prime)
                pivots[i] = {j: (-v * factor) % prime for j, v in eq.items()}
                break
            add_scaled(eq, pivots[i], eq.pop(i), prime)
    return pivots


def images(n, table, prime):
    """Solve sum(row)=1 over a prime field. Key zero represents the constant."""
    equations = ({0: prime - 1, **{i: 1 for i in row}} for row in sorted(table, key=len))
    pivots = reduce_equations(equations, prime)
    if pivots is None:
        return None
    forms = [{0: 1}]
    for i in range(1, n+1):
        if i not in pivots:
            forms.append({i: 1})
        else:
            form = {}
            for j, c in pivots.pop(i).items():
                add_scaled(form, forms[j], c, prime)
            forms.append(form)
    return forms


def equal_pair(record, prime=3):
    """Return a blocked support or None. Equal writers meeting at a port must both stall."""
    if prime not in (2, 3, 5, 7):
        raise ValueError('Choose a supported prime')
    if not record.blocked:
        return None
    table = rows(record)
    forms = images(len(record.order)-1, table, prime)
    if forms is None:
        return record.blocked[0]  # No repair exists.
    blocked = set(record.blocked)
    for row in table:
        for i, j in combinations(row, 2):
            if forms[i] == forms[j]:
                for v in (i, j):
                    if record.order[v-1] in blocked:
                        return record.order[v-1]
    return None


def exclusions(record, prime=3):
    """Yield every blocked lesson refuted by a pin, unit propagation and one field.

    After one factorization, use only its free coordinates per pin. Keep the
    original port rows for propagation. No opening row is imposed.
    """
    if prime not in (2, 3, 5, 7):
        raise ValueError('Choose a supported prime')
    table = rows(record)
    n = len(record.order)-1
    forms = images(n, table, prime)
    if forms is None:
        yield from record.blocked
        return
    incident = [[] for _ in range(n+1)]
    roots = []
    for row in table:
        if len(row) == 1:
            roots.append(row[0])
        for i in row:
            incident[i].append(row)

    def propagate(values, pending):
        while pending:
            lit = pending.pop()
            i, value = abs(lit), int(lit > 0)
            if i in values:
                if values[i] != value:
                    return False
                continue
            values[i] = value
            for row in incident[i]:
                if value:
                    pending.extend(-j for j in row if i != j)
                else:
                    other = [j for j in row if values.get(j) != 0]
                    if not other:
                        return False
                    if len(other) == 1:
                        pending.append(other[0])
        return True

    base = {}
    if not propagate(base, roots):
        yield from record.blocked
        return

    def inconsistent(pin):
        values = base.copy()
        if not propagate(values, [pin]):
            return True
        # Singleton rows and propagation to the last free slot already follow
        # linearly. A true writer in a triple needs one extra zero, since
        # the two other entries can cancel in the field.
        eq = forms[pin].copy()
        add_scaled(eq, {0: 1}, -1, prime)
        equations = [eq]
        for i, value in values.items():
            if value:
                for row in incident[i]:
                    if len(row) == 3:
                        j = next(j for j in row if j != i)
                        equations.append(forms[j].copy())
        return reduce_equations(equations, prime) is None

    # Along a binary exact-one row a positive pin is a negative pin at the
    # other end, and conversely. Cache only these reversible implications.
    cache = {}
    ids = {w: i for i, w in enumerate(record.order, 1)}
    for lesson in record.blocked:
        pin = ids[lesson]
        if pin not in cache:
            fail = inconsistent(pin)
            pending = [pin]
            while pending:
                lit = pending.pop()
                if lit in cache:
                    continue
                cache[lit] = fail
                for row in incident[abs(lit)]:
                    if len(row) == 2:
                        other = sum(row) - abs(lit)
                        pending.append(-other if lit > 0 else other)
        if cache[pin]:
            yield lesson
