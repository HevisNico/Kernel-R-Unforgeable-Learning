"""Choose the first writer after a deletion from a full M2 target.

Public input only. No successful repair, hidden formula, names or advice.
Returns a bit which preserves a completion whenever one exists. If neither
opening works, either answer is legal. The running time can be exponential.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations
from functools import reduce
from operator import xor

from signals import detect, verify
from ports import project
from affine import (guards, compress_parallel, conflict, contains, evaluate, flat,
                    indices, solve_linear, split, substitute, support)


@dataclass
class Work:
    inputs: int = 0
    clauses: int = 0
    free: int = 0
    initial: int = 0
    signed_terms: int = 0
    folds: int = 0
    projected: int = 0
    pure: int = 0
    detached: int = 0
    remaining: int = 0
    guards: int = 0
    probes: int = 0
    equations: int = 0
    shared: int = 0
    joins: int = 0
    learned: int = 0
    visits: int = 0
    forced_moves: int = 0
    max_rank: int = 0
    stop: str = ''

    def finish(self, why, bit=0):
        self.stop = why
        return bit


def public_rows(lessons, delete, opening):
    """The two alternative first attempts overlap, so the second stalls."""
    a, b = opening
    if a == b or delete in opening or delete not in lessons:
        raise ValueError('Need two different surviving opening lessons.')
    if not all(lessons.values()) or set(lessons[a]).isdisjoint(lessons[b]):
        raise ValueError('Need nonempty lessons and competing openings.')
    ports = defaultdict(list)
    for i, row in lessons.items():
        seen = set()
        for p in row:
            if p in seen:
                raise ValueError('Repeated port in one lesson.')
            seen.add(p)
            slots = ports[p]  # Keep a port even if its only writer is deleted.
            if i != delete:
                slots.append(i)
    order = [b, a] + [i for i in lessons if i not in (delete, a, b)]
    names = {x: j for j, x in enumerate(order, 1)}
    return len(order), [(1, 2)] + [tuple(names[i] for i in row) for row in ports.values()]


def read(lessons, delete, opening, work=None):
    """Return 0 to try opening[0] first, 1 to try opening[1] first."""
    return exact_one(*public_rows(lessons, delete, opening), work=work)


def odd_images(n, rows):
    """Sparse forward elimination for large catalogues. Zero names the constant."""
    pivots = {}
    for row in sorted(rows, key=len):
        eq = {0, *row}
        while eq:
            i = max(eq)
            if i == 0:
                return None
            if i not in pivots:
                pivots[i] = eq
                break
            eq ^= pivots[i]
    images = [frozenset((0,))]
    free = 0
    for i in range(1, n + 1):
        eq = pivots.pop(i, None)
        if eq is None:
            free += 1
            images.append(frozenset((free,)))
        else:
            eq.remove(i)
            images.append(reduce(xor, (images[k] for k in eq), frozenset()))
    return images


def exact_one(n, rows, work=None):
    """Read variable 1 in a system of positive exact-one rows."""
    w = Work() if work is None else work
    w.inputs = n
    clauses = project(n, rows)
    if clauses is not None:
        w.clauses = len(clauses)
        return choose(guards(clauses), w)
    img = odd_images(n, rows)
    if img is None:
        return w.finish('inconsistent parity')
    if img[1] <= {0}:
        return w.finish('parity', int(0 in img[1]))

    def one(j):
        return sum(1 << v for v in img[j]) ^ 1

    bad = set()
    for row in rows:
        if len(row) <= 2:
            continue
        # Odd parity on three writers leaves just one extra possibility.
        pairs = (row[:2],) if len(row) == 3 else combinations(row, 2)
        for i, j in pairs:
            cube = flat((one(i), one(j)))
            if cube is not None:
                bad.add(cube)
    del img
    return choose(bad, w)


def mark_component(bad, w):
    incidence = defaultdict(list)
    for cube in bad:
        for i in indices(support(cube)):
            incidence[i].append(cube)
    todo, seen = [1], set()
    while todo:
        for cube in incidence.pop(todo.pop(), ()):
            if cube not in seen:
                seen.add(cube)
                todo.extend(indices(support(cube)))
    w.detached += len(bad) - len(seen)
    return seen


def small_steps(bad, w):
    """Forget a direction outright if no more than three guards use it."""
    incidence = defaultdict(set)

    def update(cube, add):
        for i in indices(support(cube)):
            if i != 1:
                if add:
                    incidence[i].add(cube)
                else:
                    incidence[i].remove(cube)

    for cube in bad:
        update(cube, True)
    for i in sorted(incidence, key=lambda j: (len(incidence[j]), j)):
        group = incidence[i]
        if not 1 <= len(group) <= 3:
            continue
        w.projected += 1
        tests = [split(cube, 1 << i) for cube in group]
        for cube in list(group):
            update(cube, False)
            bad.remove(cube)
        for a, b in combinations(tests, 2):
            c = conflict(a, b)
            if c is not None and c not in bad:
                bad.add(c)
                update(c, True)
                if len(c) <= 1:
                    return


def prefer(bad, sign):
    """Test if an unchanged suffix always works on the selected side.

    Prove containment by identical constraints after substitution.
    Missing a containment merely postpones the decision.
    """
    sides = [set(), set()]
    for cube in bad:
        if support(cube) & 2:
            for b in (0, 1):
                c = flat((v ^ (2 | b)) if v & 2 else v for v in cube)
                if c is not None:
                    sides[b].add(c)
    return sides[sign] <= sides[1 - sign]


def by_identity(bad, w):
    """Check the signed certificate independently before using its conclusion."""
    hit = detect(bad).get(2)
    if hit is None:
        return None
    bit, proof = hit
    if not verify(bad, 2, bit, proof):
        raise ArithmeticError('Invalid signed identity.')
    w.signed_terms = len(proof)
    return w.finish('signed sum', bit)


def shared_contexts(bad):
    """Combine alternatives with the same remaining tests.

    If (r1,...,rh) is impossible and for each i the context G forbids
    ri+1=0, then G is impossible. Keep the smaller context in place of
    its h extensions. The tuples are reduced affine systems.
    """
    uses = defaultdict(set)
    for c in bad:
        for i, row in enumerate(c):
            uses[row].add(c[:i] + c[i+1:])
    new, remove = set(), set()
    for c in sorted(bad):
        alternatives = [uses.get(row ^ 1) for row in c]
        if not alternatives or not all(alternatives):
            continue
        alternatives.sort(key=len)
        for g in sorted(alternatives[0]):
            if all(g in versions for versions in alternatives[1:]):
                parents = {tuple(sorted((*g, row ^ 1), reverse=True)) for row in c}
                # Spend every parent at most once in this pass.
                if g not in new and parents.isdisjoint(remove):
                    new.add(g)
                    remove.update(parents)
    return (bad - remove) | new, len(new)


def pure_bits(bad):
    """Drop a guard if an unmarked bit can satisfy it everywhere it occurs."""
    mixed = 2
    for_zero = for_one = 0
    for c in bad:
        for r in c:
            label = r & ~1
            if label.bit_count() > 1:
                mixed |= label
            elif r & 1:
                for_one |= label
            else:
                for_zero |= label
    return (for_zero ^ for_one) & ~mixed


def join_triples(bad):
    """One simultaneous pass. Keep the two parents as well as their consequence.

    Under the same observation, opposite values of a second observation
    cannot both be forbidden. Over ordinary clauses this is resolution
    restricted to two triples sharing a literal.
    """
    uses = defaultdict(set)
    for c in bad:
        if len(c) == 3:
            for i, common in enumerate(c):
                x, y = c[:i] + c[i+1:]
                uses[common, x].add(y)
                uses[common, y].add(x)
    extra = set()
    for (common, row), left in uses.items():
        if row & 1:
            continue
        right = uses.get((common, row ^ 1), ())
        for x in left:
            for y in right:
                implied = flat((common, x, y))
                if implied is not None and implied not in bad:
                    extra.add(implied)
    return extra


def choose(bad, w):
    bad = set(bad)
    w.initial = len(bad)
    w.free = len({v for c in bad for v in indices(support(c))} | {1})
    last_sum = None
    joined = False
    while True:
        if () in bad:
            return w.finish('empty space')
        units = sorted(c[0] ^ 1 for c in bad if len(c) == 1)
        if units:
            n = max([1] + [support(c).bit_length() - 1 for c in bad])
            img = solve_linear(units, n)
            if img is None:
                return w.finish('inconsistent demands')
            if img[1] < 2:
                return w.finish('forced', img[1])
            bad = {a for c in bad if len(c) > 1
                   if (a := flat(substitute(v, img) for v in c)) is not None}
            continue
        bad = mark_component(bad, w)
        if not bad:
            return w.finish('independent')
        # A private chain may hide all the summands until projection.
        state = (w.projected, w.folds, w.detached, len(bad))
        # Try a signed sum before combining ordinary clause tables. Wait
        # until after simplification for mixed parity tables.
        if (last_sum is None or last_sum[0] != w.projected) and all(
                (r >> 1).bit_count() == 1 for c in bad for r in c):
            last_sum = state
            answer = by_identity(bad, w)
            if answer is not None:
                return answer
        folded = compress_parallel(bad)
        if len(folded) < len(bad):
            w.folds += len(bad) - len(folded)
            bad = folded
            continue
        for b in (0, 1):
            if prefer(bad, b):
                return w.finish('transfer', b)
        pure = pure_bits(bad)
        if pure:
            w.pure += pure.bit_count()
            bad = {c for c in bad if not support(c) & pure}
            continue
        before = w.projected
        small_steps(bad, w)
        if w.projected != before:
            continue
        if last_sum != state:
            answer = by_identity(bad, w)
            if answer is not None:
                return answer
        equations = probe(bad, w)
        if not equations:
            reduced, count = shared_contexts(bad)
            if not count:
                if not joined:
                    joined = True
                    extra = join_triples(bad)
                    if extra:
                        w.joins = len(extra)
                        bad.update(extra)
                        last_sum = None
                        continue
                return lift(bad, w)
            while count:
                w.shared += count
                bad = reduced
                if any(len(c) < 2 for c in bad):
                    break
                reduced, count = shared_contexts(bad)
            last_sum = None
            continue
        w.equations += len(equations)
        # A forced equation e=0 forbids the single equation e+1=0.
        bad.update((e ^ 1,) for e in equations)
        last_sum = None


def demanded(cube, bit, point):
    """Value forced by this guard when only the indicated coordinate is free."""
    required = None
    for row in cube:
        v = evaluate(row, point)
        if row & bit:
            if required == v:
                return None  # The forbidden equations disagree.
            required = 1 - v
        elif v:
            return None
    return required


def closure(graph, pending, known, point, reasons):
    """Propagate every guard with at most one undecided coordinate.

    pending may start with just the affected guards when the incoming state
    was closed. Record a reason for each forced assignment, in time order.
    """
    while pending:
        cube, mask = pending.pop()
        free = mask & ~known
        if not free:
            if contains(cube, point):
                return known, point, cube
        elif not (free & (free - 1)):
            b = demanded(cube, free, point)
            if b is not None:
                reasons.append((free, cube))
                known |= free
                if b:
                    point |= free
                pending.extend(graph[free.bit_length() - 1])
    return known, point, None


def probe(bad, w):
    """Run both readings of each bit. Keep only facts true in every repair."""
    graph = defaultdict(list)
    for c in sorted(bad):
        mask = support(c)
        for i in indices(mask):
            graph[i].append((c, mask))
    # No unary guards reach this phase. Before a pin the empty state is closed.
    equations = set()
    for i in sorted(graph):
        bit = 1 << i
        w.probes += 2
        a, x, left = closure(graph, list(graph[i]), bit, 0, [])
        b, y, right = closure(graph, list(graph[i]), bit, bit, [])
        if left is not None or right is not None:
            if left is not None:
                equations.add(bit | 1)
            if right is not None:
                equations.add(bit)
            continue
        for j in indices((a & b) ^ bit):
            # Two observed values define a Boolean function of the pin.
            value = (x >> j) & 1
            same = not ((x ^ y) >> j & 1)
            equations.add((1 << j) ^ (0 if same else bit) ^ value)
    return equations


def lift(bad, w):
    """Propagate, then project a real collision back onto the voluntary choices.

    If any guard is violated, undo only forced choices in its explanation.
    Retain the resulting obstruction across all later trials.
    """
    graph = defaultdict(list)
    guards = []
    domain = 0

    def remember(cube):
        nonlocal domain
        mask = support(cube)
        domain |= mask
        guards.append((cube, mask))
        for i in indices(mask):
            graph[i].append((cube, mask))

    for cube in sorted(bad):
        remember(cube)
    w.remaining, w.guards = domain.bit_count(), len(bad)
    side = 0
    while True:
        known = point = 0
        reasons = []
        todo = list(guards)
        while True:
            root = not known
            start = len(reasons)
            known, point, cube = closure(graph, todo, known, point, reasons)
            w.forced_moves += len(reasons) - start
            if root and known & 2:
                # Before any voluntary choice, a forced mark suffices.
                return w.finish('learned bit', (point >> 1) & 1)
            if cube is not None:
                break
            if known == domain:
                return w.finish('lifted', (point >> 1) & 1)
            if not (known & 2):
                i = 1
                point |= side << 1
            else:
                # Favor writers touching many nearly completed guards.
                score = Counter()
                for c, m in guards:
                    free = m & ~known
                    if not free or any(not r & free and evaluate(r, point) for r in c):
                        continue
                    weight = 1 << max(0, 6 - free.bit_count())
                    for j in indices(free):
                        score[j] += weight
                i = max(indices(domain & ~known), key=lambda j: score[j])
            known |= 1 << i
            w.visits += 1
            todo.extend(graph[i])

        defeat = cube
        affected = support(defeat)
        for bit, reason in reversed(reasons):
            if bit & affected:
                defeat = conflict(split(defeat, bit), split(reason, bit))
                assert defeat is not None and contains(defeat, point)
                affected = support(defeat)
        w.learned += 1
        w.max_rank = max(w.max_rank, len(defeat))
        if not defeat:
            return w.finish('no lift')
        remember(defeat)
        side ^= 1


def repair(lessons, delete, opening):
    """Optional self-reduction to an actual full replay. May require many calls."""
    n, rows = public_rows(lessons, delete, opening)
    order = [opening[1], opening[0]] + [i for i in lessons
                                         if i != delete and i not in opening]
    chosen, occupied = set(), set()
    for i, label in enumerate(order, 1):
        if not occupied.isdisjoint(lessons[label]):
            rows = [tuple(x for x in c if x != i) for c in rows]
            continue
        def name(v):
            return 1 if v == i else i if v == 1 else v
        bit = exact_one(n, [tuple(map(name, c)) for c in rows])
        if bit:
            chosen.add(label)
            occupied.update(lessons[label])
            rows.append((i,))
        else:
            rows = [tuple(x for x in c if x != i) for c in rows]
    if len(chosen.intersection(opening)) != 1:
        return None
    b = int(opening[1] in chosen)
    seq = [opening[b], opening[1-b]]
    seq += [i for i in order[2:] if i in chosen]
    seq += [i for i in order[2:] if i not in chosen]
    # Check every attempt against the original supports.
    actual = set()
    for i in seq:
        if actual.isdisjoint(lessons[i]):
            actual.update(lessons[i])
    target = {p for row in lessons.values() for p in row}
    return seq if actual == target else None
