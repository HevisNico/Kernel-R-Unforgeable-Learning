"""Public equations between one-bit parity readings, with coefficients mod 3."""
from affine import indices


def add(u, v):
    """Two bitsets store +1 and -1 coefficients modulo 3."""
    a, b = u
    c, d = v
    x, y = ~(a | b), ~(c | d)
    return ((x & c) | (y & a) | (b & d), (x & d) | (y & b) | (a & c))


def expand(cube):
    """Product of (1 + sign * parity character), omitting an invertible scale."""
    terms = [0]
    for row in cube:
        terms += [s ^ row for s in terms]
    return terms


def reduce_row(v, history, pivots):
    while True:
        j = (v[0] | v[1]).bit_length() - 1
        if j < 0:
            return -1, v, history
        if v[1] >> j & 1:
            v, history = v[::-1], history[::-1]
        if j not in pivots:
            return j, v, history
        u, trace = pivots[j]
        v = add(v, u[::-1])
        history = add(history, trace[::-1])


def detect(bad, marks=(2,)):
    """Find forced parities from damage identities. Return checkable signed lists.

    marks contains positive even masks, e.g. 2 for the first variable.
    A failed attempt carries no inference. Limit each expansion to O(m) terms
    for m input flats. The exact projection algorithm keeps *all* flats.
    """
    marks = tuple(dict.fromkeys(marks))
    columns = {s: i for i, s in enumerate((0,) + marks)}
    cap = max(2, len(bad).bit_length())
    # For ordinary clauses on distinct supports, the largest support used
    # in a putative proof has a unique top character. Its coefficient cannot
    # cancel. Avoid materializing a long chain of private names in that case.
    seen = set()
    for c in bad:
        if len(c) > cap:
            continue
        if len(c) <= 1 or any((r >> 1).bit_count() != 1 for r in c):
            break
        label = sum(r & ~1 for r in c)
        if label in seen or label in columns:
            break
        seen.add(label)
    else:
        return {}
    rows, pivots = [], {}
    for c in sorted(bad):
        if len(c) > cap:
            continue
        pos = neg = 0
        for term in expand(c):
            j = columns.setdefault(term & ~1, len(columns))
            if term & 1:
                neg |= 1 << j
            else:
                pos |= 1 << j
        j, v, trace = reduce_row((pos, neg), (1 << len(rows), 0), pivots)
        rows.append(c)
        if j >= 0:
            pivots[j] = v, trace
    out = {}
    for s in marks:
        if s not in columns or columns[s] not in pivots:
            continue
        for bit in (0, 1):
            # A nonzero scalar multiple of chi(s) - (-1)^bit.
            target = ((1 << columns[s]) | bit, 1 - bit)
            j, _, trace = reduce_row(target, (0, 0), pivots)
            if j < 0:
                out[s] = (bit, [(1 - 2 * t, rows[i])
                                for t in (0, 1) for i in indices(trace[t])])
                break
    return out


def verify(bad, mask, bit, proof):
    """Independently sum with ordinary integer coefficients, then reduce mod 3."""
    total = {}
    cap = max(2, len(bad).bit_length())
    for sign, c in proof:
        if c not in bad or sign not in (-1, 1) or len(c) > cap:
            return False
        # Expand by ordinary polynomial multiplication, keeping integer signs.
        terms = {0: sign}
        for row in c:
            label = row & ~1
            coefficient = -1 if row & 1 else 1
            shifted = {x ^ label: coefficient * v for x, v in terms.items()}
            for x, v in shifted.items():
                terms[x] = terms.get(x, 0) + v
        for key, value in terms.items():
            total[key] = total.get(key, 0) + value
    net = {s: v % 3 for s, v in total.items() if v % 3}
    return (bit in (0, 1) and set(net) == {0, mask}
            and (net[mask] * (1 - 2 * bit) + net[0]) % 3 == 0)
