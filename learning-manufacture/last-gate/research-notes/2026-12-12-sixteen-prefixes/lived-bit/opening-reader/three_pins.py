"""Look for short reverse unit propagation (RUP) proofs of an M2 opening.

The RUP checker uses just the original positive exact-one rows and proof.
The separate hybrid also uses projection and Gaussian elimination. Neither
procedure falls back to search.
"""

from collections import defaultdict
from itertools import combinations

from affine import solve_linear
from ports import project
from reader import public_rows


def occurrences(clauses):
    index = defaultdict(list)
    for clause in clauses:
        for lit in clause:
            index[lit].append(clause)
    return index


def propagate(index, pins):
    """Unit propagation on ordinary clauses. Return None on a conflict."""
    known = set()
    todo = list(pins)
    while todo:
        lit = todo.pop()
        if lit in known:
            continue
        if -lit in known:
            return None
        known.add(lit)
        for clause in index.get(-lit, ()):
            last = None
            for other in clause:
                if other in known:
                    break
                if -other not in known:
                    if last is not None:
                        break
                    last = other
            else:
                if last is None:
                    return None
                todo.append(last)
    return known


def candidates(triples):
    """Try every three-literal subset of each four-literal resolvent, once."""
    index = occurrences(triples)
    possible = set()
    for pivot in index:
        if pivot < 0:
            continue
        for left in index[pivot]:
            for right in index.get(-pivot, ()):
                row = [x for c in (left, right) for x in c if abs(x) != pivot]
                if len({abs(x) for x in row}) == 4:
                    possible.update(combinations(sorted(row), 3))
    return possible - triples


def derive(clauses):
    """Find RUP triples, then shorten common contexts twice. Keep the ancestors of units."""
    original = {tuple(sorted(c)) for c in clauses}
    triples = {c for c in original if len(c) == 3}
    index = occurrences(original)
    units = [c[0] for c in original if len(c) == 1]
    parents = {}
    for c in candidates(triples):
        # Dropping a literal from a resolvent is only a guess. Check it independently.
        if propagate(index, [*units, *(-v for v in c)]) is None:
            parents[c] = ()

    for width in (3, 2):
        tails = defaultdict(set)
        for c in original | parents.keys():
            if len(c) == width:
                for v in c:
                    tails[-v].add(tuple(x for x in c if x != v))
        # If (x or y or z) holds and all three negations have a common tail,
        # falsifying the tail forces all three literals to be false.
        for x, y, z in sorted(triples):
            for tail in tails[x] & tails[y] & tails[z]:
                if tail not in original and tail not in parents:
                    parents[tail] = tuple(tuple(sorted((*tail, -v))) for v in (x, y, z))

    needed = set()
    pending = [c for c in parents if len(c) == 1]
    while pending:
        clause = pending.pop()
        if clause not in needed and clause in parents:
            needed.add(clause)
            pending.extend(parents[clause])
    return sorted(needed, key=lambda c: (-len(c), c))


def check_steps(n, rows, proof):
    """Check each clause on raw writer IDs. Return False for a malformed or unproved step.

    Each original row is an exact-one constraint. Added proof lines are disjunctions.
    Use separate propagation code, with 1 for true and -1 for false.
    """
    incident = [[] for _ in range(n + 1)]
    roots = []
    learned = defaultdict(list)
    for row in rows:
        if not row:
            return False
        for i in row:
            incident[i].append(row)
        if len(row) == 1:
            roots.append(row[0])

    def contradicts(clause):
        state = [0] * (n + 1)
        stack = roots + [-v for v in clause]
        while stack:
            lit = stack.pop()
            i = abs(lit)
            sign = 1 if lit > 0 else -1
            if state[i]:
                if state[i] != sign:
                    return True
                continue
            state[i] = sign
            for row in incident[i]:
                if sign == 1:
                    stack.extend(-j for j in row if j != i)
                else:
                    possible = [j for j in row if state[j] != -1]
                    if not possible:
                        return True
                    if len(possible) == 1:
                        stack.append(possible[0])
            for c in learned.get(-lit, ()):
                live = [v for v in c if state[abs(v)] * v >= 0]
                if not live:
                    return True
                if len(live) == 1:
                    stack.append(live[0])
        return False

    for c in proof:
        if not isinstance(c, tuple) or not 1 <= len(c) <= 3:
            return False
        if any(type(v) is not int or not 1 <= abs(v) <= n for v in c):
            return False
        if len(set(map(abs, c))) != len(c) or not contradicts(c):
            return False
        if len(c) == 1:
            roots.append(c[0])
        else:
            for v in c:
                learned[v].append(c)
    return True


def verify(n, rows, proof):
    """Require a proof of a reading of writer 1 as the final step."""
    return bool(proof) and proof[-1] in ((1,), (-1,)) and check_steps(n, rows, proof)


def consequences(clauses, proof):
    combined = clauses + proof
    return propagate(occurrences(combined), [c[0] for c in combined if len(c) == 1])


def certify(lessons, delete, opening):
    """Return a checked (bit, proof) or None. A forced bit is conditional on repairability."""
    n, rows = public_rows(lessons, delete, opening)
    clauses = project(n, rows, keep_ids=True)
    if clauses is None:
        return None
    proof = derive(clauses)
    known = consequences(clauses, proof)
    if known is None or not ({1, -1} & known):
        return None
    bit = int(1 in known)
    last = (1 if bit else -1,)
    proof = [c for c in proof if c != last] + [last]
    if verify(n, rows, proof):
        return bit, proof
    return None


def parity_bit(clauses, known):
    """Add XOR equations only when all patterns of one parity are excluded."""
    excluded = defaultdict(set)
    for c in clauses:
        if len(c) in (2, 3) and len(set(map(abs, c))) == len(c):
            support = tuple(sorted(map(abs, c)))
            ones = frozenset(-v for v in c if v < 0)
            excluded[support, len(ones) % 2].add(ones)

    # Pack just the variables used in the linear system, keeping the mark first.
    names = {1: 1}

    def mask(i):
        return 1 << names.setdefault(i, len(names) + 1)

    equations = [mask(abs(v)) | int(v > 0) for v in sorted(known)]
    for (support, parity), patterns in excluded.items():
        if len(patterns) == 2 ** (len(support) - 1):
            equations.append(sum(map(mask, support)) | (1 - parity))
    images = solve_linear(equations, len(names))
    return images[1] if images is not None and images[1] < 2 else None


def hybrid(lessons, delete, opening):
    """Try the verified local clauses followed by one linear solve on the projection."""
    n, rows = public_rows(lessons, delete, opening)
    clauses = project(n, rows, keep_ids=True)
    if clauses is None:
        return None
    proof = derive(clauses)
    if not check_steps(n, rows, proof):
        return None
    known = consequences(clauses, proof)
    return None if known is None else parity_bit(clauses, known)
