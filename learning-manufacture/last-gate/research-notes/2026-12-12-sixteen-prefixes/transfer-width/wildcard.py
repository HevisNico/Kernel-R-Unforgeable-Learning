"""Weighted wildcard lists and the two-control construction. Python 3.10+."""
from collections import Counter
from fractions import Fraction
from math import gcd

import simultaneous as sg
import width_lists as wl


def gain(formula):
    """A rational lower bound on eight times the gain in simultaneous-gain.md (4)."""
    d = max(Counter(abs(l) for c in formula for l in c).values())
    return max(Fraction(1, 9*sg.ceiling_root(7*len(formula))),
               Fraction(1, max(64, 18*d)))


def rate(g):
    """Choose rho-g/100 <= p <= rho-g/200 by bisection."""
    lo, hi = Fraction(0), Fraction(1)
    while hi-lo > g/200:
        p = (lo+hi)/2
        if (1-p)**3 > 40*p:
            lo = p
        else:
            hi = p
    return lo-g/200


def mask(formula, word, p, weights):
    """Fix the stars by conditional expectation, in increasing variable order."""
    variables = sorted(word)
    costs = dict(zip(variables, weights[len(formula):], strict=True))
    incident = {v: [] for v in variables}
    active = {}
    for j, c in enumerate(formula):
        if wl.fails(c, word):
            active[j] = 3
            for l in c:
                incident[abs(l)].append(j)
    out = word.copy()
    for v in variables:
        hits = [j for j in incident[v] if j in active]
        # If v stays ordinary the other undecided positions must all stay ordinary.
        loss = sum(weights[j]*(1-p)**(active[j]-1) for j in hits)
        if loss > 5*costs[v]:
            out[v] = "*"
            for j in hits:
                del active[j]
        else:
            for j in hits:
                active[j] -= 1
    return out


def construct(formula, k, check=False):
    """Produce 2k entries. Enable check only on satisfiable inputs."""
    if k < 3 or k % 2 == 0:
        raise ValueError("use an odd cycle of length at least three")
    variables, encoded = sg.masks(formula)
    m, n = len(formula), len(variables)
    g = gain(formula)
    p = rate(g)
    b = (m+n).bit_length()
    h = sg.ceiling_root((2*k+b-1)//b)
    weights = [1]*(m+n)
    words = []
    for _ in range(2*k):
        bits = sg.response(encoded, weights[:m], n)
        word = {v: (bits >> j) & 1 for j, v in enumerate(variables)}
        if check:
            cost = sum(w for c, w in zip(formula, weights) if wl.fails(c, word))
            assert 8*cost <= (1-g)*sum(weights[:m])
        out = mask(formula, word, p, weights)
        words.append(out)
        # Units of one fifth. The last n events charge a full row per star.
        loss = [int(wl.fails(c, out)) for c in formula]
        loss.extend(5*int(out[v] == "*") for v in variables)
        if check:
            assert sum(w*a for w, a in zip(weights, loss)) <= 5*p*sum(weights)
        weights = [w*(5*h+a) for w, a in zip(weights, loss)]
        common = gcd(*weights)
        weights = [w//common for w in weights]
    return words


def separate(inst):
    """Split an anchored instance into two controls and two trees per variable.

    Keep the representatives at their old IDs and append links after all
    translated rows. The returned lift accepts a word of the original system.
    """
    s, m = inst["s"], inst["m"]
    g = 1+max(inst["cycle"])
    rows = (inst["rows"][:s] + [(g,u,v) for _,u,v in inst["rows"][s:]]
            + [(m,-g,g+1), (g,-m,g+2)])
    translated, links, copies, depth = copy_trees(rows)

    def lift(x):
        word = {**x, g: x[m], g+1: 0, g+2: 0}
        y = {a: word[v] for v, group in copies.items() for a, _ in group}
        y.update({z: 0 for _, _, z in links})
        return y
    return translated + links, depth, lift, g


def copy_trees(rows):
    """Use opposite trees with common leaves. Keep each copy's depth for cuts."""
    degree = Counter(abs(l) for row in rows for l in row)
    top = max(degree)

    def fresh():
        nonlocal top
        top += 1
        return top

    leaves, copies, links, depth = {}, {}, [], {}
    for v, d in sorted(degree.items()):
        h = (d-1).bit_length()
        depth[v] = h+1
        tips = [fresh() for _ in range(1 << h)]
        leaves[v] = tips.copy()
        copies[v] = [(v, 0)] + [(a, h+1) for a in tips]
        for inward in (False, True):
            layer = [v]
            for t in range(1, h+2):
                new = tips if t == h+1 else [fresh() for _ in range(1 << (t-1))]
                if t <= h:
                    copies[v].extend((a, t) for a in new)
                for i, a in enumerate(new):
                    b = layer[i//2]
                    links.append((a, -b, fresh()) if inward else (b, -a, fresh()))
                layer = new
    translated = [tuple((1 if l > 0 else -1)*leaves[abs(l)].pop() for l in row)
                  for row in rows]
    return translated, links, copies, depth
