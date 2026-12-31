"""Checks for first-origin.md, using Python 3.10+ and the local interval library.

No external data. The hybrid argument in the note connects the checks below.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations, product
from math import factorial, prod
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace

p = SimpleNamespace(**run_path(str(Path(__file__).with_name("paired_read.py"))))
C, L, G, U, eps = p.C, p.L, p.G, p.U, p.eps
h, exp, D, birth = p.h, p.exp, p.D, p.BIRTH
FIRE, MARK, DONE = p.FIRE, p.MARK, p.DONE
VIEWS = range(4)
WORDS = tuple(product((0, 1), repeat=4))


def indistinguishability():
    # Fix reader words in the same order as object words. Permute links for
    # each view independently, preserving the signs at all named terminals.
    batches = wirings = queries = 0
    for n in range(1, 4):
        ids = range(n)
        for words in combinations_with_replacement(WORDS, n):
            batches += 1
            by_view = []
            counts = []
            for j in VIEWS:
                counts.append(Counter(w[j] for w in words))
                by_view.append([a for a in permutations(ids)
                                if all(words[i][j] == words[a[i]][j] for i in ids)])
            expected = prod(factorial(c) for row in counts for c in row.values())
            seen = 0
            union, common = set(), set(product(ids, ids))
            for links in product(*by_view):
                live = {(i, links[0][i]) for i in ids
                        if all(a[i] == links[0][i] for a in links)}
                union |= live
                common &= live
                seen += 1
            assert seen == expected
            wirings += seen
            for i, r in product(ids, repeat=2):
                queries += 1
                possible = words[i] == words[r]
                forced = possible and all(counts[j][words[i][j]] == 1 for j in VIEWS)
                assert ((i, r) in union) == possible
                assert ((i, r) in common) == forced
    assert (batches, wirings, queries) == (968, 95768, 7904)
    print(f"Signs alone: {batches} multisets, {wirings} wirings, {queries} pair queries.")


def chain(inputs):
    # Entry i holds one sign or no incident pulse. Layer zero is the
    # union of the two mutually exclusive sign outputs. No index is sent.
    n = len(inputs)
    left = [tuple(s is not None for s in inputs)]
    right = left.copy()
    for _ in range(1, n):
        left.append((False,) + left[-1][:-1])
        right.append(right[-1][1:] + (False,))
    return tuple([(k, s) for k in range(n) for s in (0, 1)
                  if left[k][i] and right[n-1-k][i] and inputs[i] == s]
                 for i in range(n))


def gates():
    cases = 0
    for n in range(1, 9):
        for inputs in product((None, 0, 1), repeat=n):
            cases += 1
            for i, outputs in enumerate(chain(inputs)):
                # For the correct k the two wave origins are the endpoints.
                active = None not in (inputs[0], inputs[i], inputs[-1])
                assert outputs == ([(i, inputs[i])] if active else [])
    assert cases == 9840
    print(f"Path: {cases} single-view inputs through n=8, including missing signs.")


def angular():
    # Coordinates relative to the rank. Every detector may err independently.
    spread, err = Q(1, 2), Q(1, 8)
    lo, hi = -err, spread+err
    assert -Q(1, 4) < lo <= hi < Q(3, 4)
    margin = min(lo+Q(1, 4), Q(3, 4)-hi)
    assert margin == Q(1, 8)
    print(f"Angular selector: at least {margin} projected unit to either bin boundary.")


def routing():
    # All partial one-to-one wirings of a single view, with a sign on
    # each actual link. Use bitsets for the 32 (rank,word) rows per body.
    ids = range(2)
    rows = tuple(product(ids, WORDS))
    effects = []
    for j in VIEWS:
        choices = []
        values = [None] + list(product(ids, (0, 1)))
        for links in product(values, repeat=2):
            targets = [e[0] for e in links if e is not None]
            if len(set(targets)) != len(targets):
                continue
            obj, reader = [0, 0], [0, 0]
            for i, edge in enumerate(links):
                if edge is None:
                    continue
                r, sign = edge
                mask = sum(1 << bit for bit, (k, w) in enumerate(rows)
                           if k == i and w[j] == sign)
                obj[i] |= mask
                reader[r] |= mask
            choices.append((links, obj, reader))
        assert len(choices) == 17
        effects.append(choices)

    count = accepted = 0
    for batch in product(*effects):
        links, obj, reader = zip(*batch)
        for i, r in product(ids, repeat=2):
            count += 1
            mask = (1 << len(rows))-1
            for j in VIEWS:
                mask &= obj[j][i] & reader[j][r]
            actual = all(a[i] is not None and a[i][0] == r for a in links)
            assert bool(mask) == actual
            if actual:
                accepted += 1
                word = tuple(a[i][1] for a in links)
                assert mask == 1 << rows.index((i, word))
    assert count == 4*17**4 and accepted == 4*6**4
    print(f"Row filter: {17**4} two-object preparations, {count} pairs, {accepted} matches.")

def timing():
    p.s.cell_bounds()
    lo, hi = Q(".666573"), Q(".666574")
    assert (2*L*h(1)).hi < FIRE
    assert (birth*h(lo)).hi < FIRE < (birth*h(hi)).lo
    # Example of one fixed delay interval, including n=1,...,32.
    assert lo+Q("1.33343") >= 2
    assert 32*(hi+Q("1.33351")-2) <= Q(".003")
    skew = Q(".003")
    assert skew + MARK < lo and skew + 1 < Q("1.095")
    assert skew + hi < 1 and skew+DONE < Q("1.83")
    # Deviation from the public central input at 2n+2+16j.
    direct = p.Box(lo, hi+skew) + Q("1.334") - 2
    back = direct + p.Box(lo, hi) + Q(".334") - 1
    direct.inside(0, ".004")
    back.inside(0, ".005")
    (p.Box(lo, hi)+Q("1.334")).inside(2, "2.004")
    delay = Q(".005")
    assert (eps+(C+L)*h(1)).hi < Q(".837") < FIRE
    assert (eps+birth*h(".60")).hi < FIRE < (birth*h(Q(".72")-delay)).lo
    assert delay+MARK < Q(".20") and Q(".72") < Q("1.095")
    assert delay+DONE < Q("1.83")
    assert (p.Box(".9")*exp(-(15-delay)/2)).hi < eps.lo
    assert (eps+(G+2*U)*h(".20")).hi < FIRE < (G*h(".46")).lo
    # The additional C follows the fourth slot, even on a previously high row.
    assert delay+DONE < Q("2.30")
    assert Q(".20")+1+(D/p.Box(".28")).lo > Q("2.30")+delay+DONE
    assert Q(".72")+Q("12.5") < 16
    assert Q(".08")+Q(".10") == p.RATE
    assert Q(".46") < Q(".50") and Q(".52")+MARK < Q(".90")
    assert (eps+C*h(".90")+2*L*h(".40")).hi < FIRE
    assert (C*h(".96")+2*L*h(".44")).lo > FIRE
    assert Q(".52")+DONE < Q("1.83")
    assert Q(".08")+6*Q(".20") >= Q("1.10")
    print("0.666573 < f < 0.666574. Hop delays [1.33343,1.33351] work through n=32.")
    print("Row ages: A in (0,0.004), B in (0,0.005), last extra C in (2.30,2.305).")
    print("Complete matching row b=0.18. Other rows b=1.10.")
    p.clean()
    p.overlap()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    indistinguishability()
    gates()
    angular()
    routing()
    timing()
