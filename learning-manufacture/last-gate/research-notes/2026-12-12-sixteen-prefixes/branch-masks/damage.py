"""Compare clause violations as Boolean functions over F2. Run with --json for a single instance."""
from itertools import product
import json
import sys


def simplify(clauses, mark, bit):
    for clause in clauses:
        if not 1 <= len(clause) <= 3 or not all(type(a) is int and a for a in clause):
            raise ValueError("Expected one to three nonzero signed integers per clause")
        if (mark if bit else -mark) in clause:
            yield None
        else:
            yield tuple(l for l in clause if abs(l) != mark)


def damage(clause):
    """Multilinear polynomial over F2 represented by a set of monomials."""
    if clause is None:
        return set()
    terms = {()}
    for a in clause:
        out = set(terms) if a > 0 else set()
        for m in terms:
            out.symmetric_difference_update({tuple(sorted(set(m) | {abs(a)}))})
        terms = out
    return terms


def rank(rows):
    pivots = {}
    for row in rows:
        vec = set(row)
        while vec:
            pivot = max(vec)
            if pivot not in pivots:
                pivots[pivot] = vec
                break
            vec ^= pivots[pivot]
    return len(pivots)


def compare(clauses, mark):
    if type(mark) is not int or mark <= 0:
        raise ValueError("Expected a positive mark")
    D = [[damage(c) for c in simplify(clauses, mark, b)] for b in (0, 1)]
    ranks = [rank(A) for A in D]
    joint = rank(D[0]+D[1])
    blocked = [rank(A+[{()}]) == ranks[b] for b, A in enumerate(D)]
    # If D_b spans D_(1-b), every solution at b also works
    # at 1-b. The promise then rules out b.
    rejected = [b for b in (0, 1) if blocked[b] or ranks[b] == joint]
    return {"ranks": ranks, "joint_rank": joint, "linear_refutations": blocked,
            "orientation": 1-rejected[0] if len(rejected) == 1 else None}


def triangle_pair(x,a,b,c,d,relax=False):
    return [(-x,a),(-a,b),(-b,-x),(x,c),(-c,d),(-d,-x if relax else x)]


def joined(A, B, m):
    return [(m,*c) for c in A] + [(-m,*c) for c in B]


def check(F, m, expected, answer):
    result = compare(F, m)
    counts = [0,0]
    for x in product((0,1), repeat=m-1):
        for b in (0,1):
            a = (None,*x,b)
            truth = [int(not any(a[abs(l)] == (l>0) for l in c)) for c in F]
            polys = [damage(c) for c in simplify(F,m,b)]
            assert truth == [sum(all(a[j] for j in mon) for mon in p)%2 for p in polys]
            counts[b] += int(not any(truth))
    assert counts == expected and result['orientation'] == answer
    assert not any(result['linear_refutations'])
    print(dict(solutions=counts, **result))


def examples():
    G = triangle_pair(1,2,3,4,5)
    F = joined(G+[(-1,-2)],[(-1,3)],6)
    d0,d1 = [[damage(c) for c in simplify(F,6,b)] for b in (0,1)]
    assert d1[-1] == d0[0]^d0[2]^d0[6]
    check(F,6,[0,24],1)
    for flip in (False,True):
        A = triangle_pair(1,2,3,4,5,flip)
        B = triangle_pair(6,2,4,3,5,not flip)
        check(joined(A,B,7),7,[6,0] if flip else [0,6],None)


if __name__ == '__main__':
    if sys.argv[1:] == ['--json']:
        print(json.dumps(compare(**json.load(sys.stdin))))
    else:
        if not __debug__:
            raise RuntimeError("Assertions must be enabled")
        examples()
