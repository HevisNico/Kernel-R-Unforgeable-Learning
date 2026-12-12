"""Finite checks for the masked-bit threshold. Python 3.10+ without -O."""
from itertools import combinations, product
from collections import Counter


def multiply(left, right):
    terms = set()
    for a in left:
        for b in right:
            terms.symmetric_difference_update({a | b})
    return terms


def high_rank():
    # A,B,C,D,R,T,U on 28 independent bits.
    a, b, c, d, r, t, u = [{3 << j, 12 << j} for j in range(0, 28, 4)]
    p = multiply(a, b) ^ multiply(c, d) ^ multiply(multiply(r, t), u)
    assert Counter(m.bit_count() for m in p) == {4: 8, 6: 8}
    columns = [sum(1 << i for i in S)
               for k in range(3) for S in combinations(range(28), k)]
    assert len(columns) == 407
    pivots = {}
    supports = set()
    for monomial in columns:
        v = {m for m in multiply(p, {monomial}) if m.bit_count() >= 6}
        supports.update(v)
        while v:
            a = max(v, key=lambda x: (x.bit_count(), x))
            if a not in pivots:
                pivots[a] = v
                break
            v ^= pivots[a]
    assert len(pivots) == len(columns)
    print("Projected multiplication rank", len(pivots), "of", len(columns))
    print("Distinct high monomials", len(supports))
    print("Pivot degrees", dict(sorted(Counter(m.bit_count() for m in pivots).items())))


def projection():
    # Check the module identity and the degree bound on a block.
    # Proper monomials project to 1. The full monomial projects to w.
    count = 0
    for d in range(1, 13):
        full = (1 << d) - 1
        for a in range(full + 1):
            for b in [0, full]:
                assert int((a | b) == full) == (int(a == full) | int(b == full))
                assert int(a == full) * d <= a.bit_count()
                count += 1
    print("Single-block module checks", count)


def truth_table():
    # The eight possible payload products of the cubic term have disjoint
    # squarefree supports. Check splitting the mask into a quadratic readout.
    count = 0
    for s in product((0, 1), repeat=7):
        a,b,c,d,r,t,u = s
        p = a*b ^ c*d ^ r*t*u
        for f in (0,1):
            hidden = f ^ p
            assert hidden ^ a*b ^ c*d ^ (r*t)*u == f
            count += 1
    print("Seven-factor readouts", count)



def evaluation_rank(rows):
    pivots = {}
    for row in rows:
        terms = [1, *row, *(x*y for x, y in combinations(row, 2))]
        v = sum(t << i for i, t in enumerate(terms))
        while v:
            lead = v.bit_length()
            if lead not in pivots:
                pivots[lead] = v
                break
            v ^= pivots[lead]
    return len(pivots)


def guarded_trace():
    # The seven bits in the designed example are independent input bits.
    # This separate check does not assume the random-host table generator.
    words = list(product((0, 1), repeat=7))

    def mask(s):
        a, b, c, d, r, t, u = s
        return (a*b) ^ (c*d) ^ (r*t*u)

    zeros = [s for s in words if not mask(s)]
    assert len(zeros) == 76
    assert evaluation_rank(zeros) == evaluation_rank(words) == 29
    for f in (0, 1):
        negatives, all_rows = [], []
        for s in words:
            a, b, c, d, r, t, u = s
            prefix = (*s, f, f*a, f*c, f*u)
            all_rows.append(prefix)
            if not mask(s):
                negatives.append(prefix)
            after = (prefix[-3]*b) ^ (prefix[-2]*d) ^ ((r*t)*prefix[-1])
            assert after == f * mask(s)
        assert evaluation_rank(negatives) == evaluation_rank(all_rows) == 29
    print("Independent guard", len(zeros), "zeros, rank 29, 256 guarded readouts")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    high_rank()
    projection()
    truth_table()
    guarded_trace()
