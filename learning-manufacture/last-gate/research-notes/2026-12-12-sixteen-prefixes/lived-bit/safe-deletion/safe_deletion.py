"""One safe deletion after the last M2 writer is lost. Python 3.10+, standard library.

A lesson is identified by its distinct, nonempty support of integer ports.
The original recording keeps its last writer D. Repairs omit D and allow free order.
"""

from collections import Counter
from itertools import combinations, count

from matching import cover_by_pairs


class Recording:
    """Replay the supplied order and check the width, incidence and last-write conditions."""

    def __init__(self, order):
        self.order = tuple(map(frozenset, order))
        if not self.order or len(set(self.order)) != len(self.order):
            raise ValueError("Expected a nonempty order of distinct supports")
        if any(not 1 <= len(s) <= 3 for s in self.order):
            raise ValueError("Each support must contain one to three ports")
        degrees = Counter(p for s in self.order for p in s)
        if not all(isinstance(p, int) for p in degrees) or max(degrees.values()) > 3:
            raise ValueError("Use integer ports of incidence at most three")

        occupied, writers, blocked = set(), [], []
        for s in self.order:
            if s.isdisjoint(occupied):
                writers.append(s)
                occupied.update(s)
            else:
                blocked.append(s)
        self.last = self.order[-1]
        if occupied != degrees.keys() or writers[-1] != self.last or len(self.last) != 1:
            raise ValueError("The order must fill every port and end with a writing singleton")
        self.ports = frozenset(occupied)
        self.writers = tuple(writers)
        self.blocked = tuple(blocked)

    def conflict(self):
        """Return two blocked lessons sharing a port, or None if none do."""
        seen = {}
        for s in self.blocked:
            for p in sorted(s):
                if p in seen:
                    return seen[p], s
                seen[p] = s
        return None

    def without(self, lesson):
        if lesson not in self.blocked:
            raise ValueError("The selector must name a blocked lesson")
        return Recording(s for s in self.order if s != lesson)


def choose_safe(record):
    """Return one safe blocked support, or None in the conflict-free case.

    Test for a cover without D or u. If that fails, every repair uses u and
    therefore omits v. At most 2**t matching tests for t three-port lessons.
    """
    pair = record.conflict()
    if pair is None:
        return None
    u, v = pair
    candidates = [s for s in record.order[:-1] if s != u]
    triples = [s for s in candidates if len(s) == 3]
    small = [s for s in candidates if len(s) <= 2]
    for k in range(min(len(triples), len(record.ports) // 3) + 1):
        for chosen in combinations(triples, k):
            covered = frozenset().union(*chosen)
            if len(covered) != 3 * k:
                continue
            remaining = (s for s in small if s.isdisjoint(covered))
            if cover_by_pairs(record.ports - covered, remaining):
                return u
    return v


def terminal(record):
    """Decide repairability by following the component of D once blocked supports are disjoint."""
    if record.conflict() is not None:
        raise ValueError("Terminal propagation requires disjoint blocked lessons")
    owner = {p: w for w in record.writers for p in w}
    alternative = {p: b for b in record.blocked for p in b}
    lost = {record.last}
    pending = [record.last]
    while pending:
        for p in pending.pop():
            if p not in alternative:
                return False
            for q in alternative[p]:
                w = owner[q]
                if w not in lost:
                    lost.add(w)
                    pending.append(w)
    return True


def repairable(record, selector=choose_safe):
    """Iterate a supplied selector. The default has exponential worst-case time."""
    while record.conflict() is not None:
        record = record.without(selector(record))
    return terminal(record)


def split_blocked(record):
    """Replace each blocked support by copies that all write together or all stall.

    Return the new reference and a map from each possible answer to the old support.
    """
    fresh = count(max(record.ports) + 1)
    writers = list(record.writers[:-1])
    project = {}
    for lesson in record.blocked:
        private = []
        for p in sorted(lesson):
            c = next(fresh)
            private.append(c)
            project[frozenset((p, c))] = lesson
        writers.append(frozenset(private))
    return Recording([*writers, *project, record.last]), project


def split_writers(record):
    """Turn each nonfinal writer into pairs. A safe control deletion keeps its old writer.

    A blocked neighbour of that writer then gives a safe answer on the input.
    """
    fresh = count(max(record.ports) + 1)
    neighbour = {p: b for b in record.blocked for p in b}
    writers = []
    project = {b: b for b in record.blocked}
    for w in record.writers[:-1]:
        neighbours = [neighbour[p] for p in sorted(w) if p in neighbour]
        if not neighbours:
            # This writer is mandatory and independent. Drop it and its ports.
            continue
        private = []
        for p in sorted(w):
            q = next(fresh)
            private.append(q)
            writers.append(frozenset((p, q)))
        project[frozenset(private)] = neighbours[0]
    return Recording([*writers, *project, record.last]), project


def via_splits(record, selector=choose_safe):
    """Pull back one choice. Rebuild both transformations on each call during pruning."""
    if record.conflict() is None:
        return None
    pairs, copies = split_blocked(record)
    final, controls = split_writers(pairs)
    return copies[controls[selector(final)]]
