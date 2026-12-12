"""Clause-only necessary tests and certified selector traces, Python 3.10+.

Variables 1..4 are the selector in little-endian order. All conclusions are
one-sided on arbitrary CNFs. This program never asserts satisfiability.
Run 'python3 public_recovery.py input.cnf' or add '--mode flow|project|pairs|leaves'.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
import json
from block_projection import leaf_units, strip_free_pieces


class NoMatch(Exception):
    """The structured procedure has no conclusion."""


def require(condition):
    if not condition:
        raise NoMatch()


def truth_rank(columns):
    pivots = {}
    for c in columns:
        while c:
            i = c.bit_length()
            if i not in pivots:
                pivots[i] = c
                break
            c ^= pivots[i]
    return len(pivots)


def report(candidates, method, **info):
    keep = sorted(set(candidates))
    out = dict(method=method, candidates=keep, delete_one=next(
        (i for i in range(16) if i not in keep), None), **info)
    if not keep:
        out["status"] = "empty batch"
        return out
    out["status"] = "safe deletion" if len(keep) < 16 else "inconclusive"
    if len(keep) != 1:
        return out
    # A two-product trace on the four selector variables, with a quadratic readout.
    j = keep[0]
    full = 65535
    x = [sum(1 << i for i in range(16) if (i >> k) & 1) for k in range(4)]
    a, b = [x[k] if j & (1 << k) else full ^ x[k] for k in range(2)]
    g = a & b
    h = g & x[2]
    base = [full] + x + [g, h]
    cols = [y & z for y in base for z in base]
    rank = truth_rank(cols)
    exposed = [i for i in range(16) if truth_rank(cols+[1 << i]) == rank]
    dep = full ^ a
    require(rank == 14 and len(exposed) == 4 and j in exposed and dep
            and not (dep & (1 << j))
            and all((dep & c).bit_count() % 2 == 0 for c in cols))
    out.update(trace=dict(rank=rank, exposed=exposed, gate_tables=[g, h],
                          dependence=dep), delete_one=(dep & -dep).bit_length()-1)
    return out


def clean(clauses):
    out = set()
    for c in clauses:
        if any(type(x) is not int or x == 0 for x in c):
            raise ValueError("Nonzero integer literals only.")
        if any(-v in c for v in c):
            continue
        row = tuple(sorted(set(c), key=abs))
        if len(row) > 3:
            raise ValueError("Expected clauses of width at most three.")
        out.add(row)
    return out


def scope(c):
    return tuple(map(abs, c))


def allowed(rows, names):
    # Return assignments satisfying every clause in the block.
    pos = {k: i for i, k in enumerate(names)}
    tests = []
    for c in rows:
        mask = sum(1 << pos[abs(t)] for t in c)
        fail = sum(1 << pos[-t] for t in c if t < 0)
        tests.append((mask, fail))
    return [v for v in range(1 << len(names)) if all(
        v & mask != fail for mask, fail in tests)]


def forced(rows, cap):
    """Join clauses sharing at least two variables. Learn only verified units."""
    parent = list(range(len(rows)))
    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    seen = {}
    for idx, row in enumerate(rows):
        for pair in combinations(scope(row), 2):
            parent[find(idx)] = find(seen.setdefault(pair, idx))
    parts = defaultdict(list)
    for i, c in enumerate(rows):
        parts[find(i)].append(c)
    units = set()
    hist = Counter()
    for block in parts.values():
        names = sorted({abs(k) for c in block for k in c})
        if len(names) > cap:
            continue
        sat = allowed(block, names)
        if not sat:
            return None, hist
        for i, k in enumerate(names):
            if all((t ^ sat[0]) & (1 << i) == 0 for t in sat):
                units.add(k if (sat[0] >> i) & 1 else -k)
        if len(sat) == 1:
            hist[(len(names), len(block))] += 1
    return units, hist


def restore_connectors(rows):
    """Exactly eliminate the three private arms of each detected connector."""
    occ = defaultdict(list)
    for c in rows:
        for t in c:
            occ[abs(t)].append(c)
    used, add = set(), set()
    for c in rows:
        if len(c) != 3 or c in used:
            continue
        links = []
        for t in c:
            if abs(t) <= 4 or len(occ[abs(t)]) != 2:
                break
            link = next(q for q in occ[abs(t)] if q != c)
            if link in used or len(link) != 2 or -t not in link:
                break
            links.append(link)
        if len(set(links)) != 3:
            continue
        ends = tuple(next(u for u in link if u != -t) for link,t in zip(links,c))
        if set(scope(ends)) & set(scope(c)):
            continue
        # The eliminated variables occur only here. Disjoint patches cannot
        # share a private variable since it has exactly two occurrences.
        used.update(links+[c])
        add.update(clean([ends]))
    return (rows-used) | add, len(used)//4


def projected(clauses, cap=None, separators=True, boundary=True):
    """Exact block reasoning, with a polynomial cap even if omitted."""
    rows = clean(clauses)
    if cap is None:
        cap = max(9, (len(rows)+1).bit_length()-1)
    if not 1 <= cap <= max(9, (len(rows)+1).bit_length()-1):
        raise ValueError("Truth-table budget exceeds the polynomial cap.")
    pins, hist, joins = set(), Counter(), 0
    parts = Counter()
    limit = max(len(rows), 1)
    if boundary:
        rows, effort = strip_free_pieces(rows,limit)
        parts.update(effort)
    while True:
        units, stats = forced(list(rows), cap)
        hist.update(stats)
        if separators and units == set() and rows:
            units, effort = leaf_units(rows,limit)
            parts.update(effort)
        if units is None or any(-t in (pins | units) for t in pins | units):
            return report([], 'projection')
        if units:
            pins |= units
            rows = {tuple(t for t in c if -t not in units)
                    for c in rows if not any(t in units for t in c)}
        rows, num = restore_connectors(rows)
        joins += num
        if not units and not num:
            break
    keep = [j for j in range(16) if all(
        bool(j & (1 << (abs(t)-1))) == (t > 0) for t in pins if abs(t) <= 4)]
    return report(keep, 'projection', fixed_variables=len(pins),
                  restored_centers=joins, separator_stats=dict(parts), unresolved_clauses=len(rows),
                  singleton_blocks={f"{k[0]} vars, {k[1]} clauses": v
                                    for k,v in sorted(hist.items())})


def plus(row, key, value):
    if value:
        val = row.get(key, 0) + value
        if val:
            row[key] = val
        else:
            row.pop(key, None)


def relation(terms):
    """Integer affine expression for the supplied signed literals."""
    r = {}
    for coeff, t in terms:
        plus(r, abs(t), coeff if t > 0 else -coeff)
        if t < 0:
            plus(r, 0, coeff)
    return r


def value(ids, t, z):
    return ((z >> ids.index(abs(t))) & 1) ^ (t < 0)


def parse_equations(clauses):
    """Certify each small integer equation from its own public truth table."""
    groups = defaultdict(list)
    for c in clean(clauses):
        require(len(c) in (1, 3))
        groups[scope(c)].append(c)
    xor, ands, sums, links, given = {}, {}, [], [], {}
    for ids, block in groups.items():
        pts = allowed(block, ids)
        require(pts)
        if len(ids) == 1:
            given[ids[0]] = pts[0]
            continue
        if len(pts) == 3:
            sums.append((ids, pts))
            continue
        require(len(pts) == 4)
        counts = [sum(value(ids, t, z) for z in pts) for t in ids]
        if all(n == 2 for n in counts):
            if len({z.bit_count() & 1 for z in pts}) == 1:
                xor[ids] = pts
                continue
            pairs = [(a,b) for a,b in combinations(ids,2)
                     if len({value(ids, a,z)^value(ids, b,z) for z in pts}) == 1]
            require(len(pairs) == 1)
            a,b = pairs[0]
            links.append((a, -b if value(ids, a,pts[0]) != value(ids, b,pts[0]) else b))
            continue
        rare = [k for k,n in zip(ids,counts) if n in (1,3)]
        require(len(rare) == 1)
        w = rare[0]
        if counts[ids.index(w)] == 3:
            w = -w
        z = next(z for z in pts if value(ids, w,z))
        a,b = [k if value(ids, k,z) else -k for k in ids if k != abs(w)]
        require(all(value(ids, w,z) == value(ids, a,z)*value(ids, b,z) for z in pts))
        pair = tuple(sorted([abs(a), abs(b)]))
        require(pair not in ands)
        ands[pair] = (a,b,w)
    eqs, produced, carries = [], set(), {}
    for ids, pts in xor.items():
        matching = [pair for pair in combinations(ids,2) if pair in ands]
        require(len(matching) == 1)
        pair = matching[0]
        a,b,c = ands[pair]
        s = next(t for t in ids if t not in pair)
        if value(ids, s,pts[0]) != (value(ids, a,pts[0]) ^ value(ids, b,pts[0])):
            s = -s
        require(all(value(ids, s,z) == (value(ids, a,z)^value(ids, b,z)) for z in pts))
        eqs.append(relation([(1,a),(1,b),(-1,s),(-2,c)]))
        produced.update([abs(c),abs(s)])
        carries[abs(c)] = c
    require(len(ands) == len(xor) and eqs)
    for ids, pts in sums:
        pair = [carries[t] for t in ids if t in carries]
        require(len(pair) == 2)
        a,b = pair
        s = next(t for t in ids if t not in carries)
        if value(ids, s,pts[0]) != value(ids, a,pts[0])+value(ids, b,pts[0]):
            s = -s
        require(all(value(ids, s,z) == value(ids, a,z)+value(ids, b,z) for z in pts))
        eqs.append(relation([(1,a),(1,b),(-1,s)]))
        produced.add(abs(s))
    copies = []
    for a,b in links:
        if a in produced or abs(b) in produced:
            require(a in produced and abs(b) in produced)
            eqs.append(relation([(1,a),(-1,b)]))
        else:
            copies.append((a,b))
    for a in list(given):
        if a in produced:
            eqs.append({a:1, 0:-given.pop(a)})
    return eqs, produced, copies, given



def balanced_components(rows, cancel):
    """Integer combinations cancelling each designated two-occurrence column."""
    uses = defaultdict(list)
    for i, row in enumerate(rows):
        for v, c in row.items():
            if v in cancel and c:
                uses[v].append((i,c))
    require(set(uses) == cancel)
    graph = [[] for _ in rows]
    for v, pair in uses.items():
        require(len(pair) == 2)
        (i,a),(j,b) = pair
        graph[i].append((j,a,b))
        graph[j].append((i,b,a))
    weights = {}
    for start in range(len(rows)):
        if start in weights:
            continue
        weights[start] = Fraction(1)
        todo = [start]
        for i in todo:
            for j,a,b in graph[i]:
                t = -weights[i]*a/b
                if j not in weights:
                    weights[j] = t
                    todo.append(j)
                else:
                    require(weights[j] == t)
        den = lcm(*(weights[i].denominator for i in todo))
        result = {}
        for i in todo:
            scale = int(weights[i]*den)
            for k,c in rows[i].items():
                plus(result,k,c*scale)
        require(not (set(result) & cancel))
        # Every operation above is addition of certified integer equations.
        yield result


def collapse_sources(copies, given):
    g = defaultdict(list)
    for a,b in copies:
        g[a].append((abs(b), b<0))
        g[abs(b)].append((a, b<0))
    alias = {}
    for start in sorted(g):
        if start in alias:
            continue
        todo = [start]
        alias[start] = start
        for v in todo:
            for w,flip in g[v]:
                dest = -alias[v] if flip else alias[v]
                if w not in alias:
                    alias[w] = dest
                    todo.append(w)
                else:
                    require(alias[w] == dest)
    require(not (set(alias) & set(given)))
    require(not any(k <= 4 for k in alias))
    return alias


def lift(row, modulus):
    # Constant term included explicitly. Retain centered representatives.
    centered = {}
    for key,c in row.items():
        a = c % modulus
        plus(centered,key,a-modulus if 2*a > modulus else a)
    c = centered.pop(0,0)
    lo = c + sum(min(a,0) for a in centered.values())
    hi = c + sum(max(a,0) for a in centered.values())
    first = -((-lo)//modulus)
    last = hi//modulus
    require(first == last)
    return centered, first*modulus-c


def flow(clauses):
    eqs, produced, copies, given = parse_equations(clauses)
    require(all(v > 4 for v in produced | set(given)))
    alias = collapse_sources(copies,given)
    vertices = []
    for bal in balanced_components(eqs,produced):
        row = {}
        for k,c in bal.items():
            if k in given:
                plus(row,0,c*given[k])
            elif not k:
                plus(row,0,c)
            else:
                r = alias.get(k,k)
                if r < 0:
                    plus(row,0,c)
                plus(row,abs(r),c if r > 0 else -c)
        vertices.append(row)
    freq = Counter(k for row in vertices for k in row if k > 4)
    layers = defaultdict(list)
    for row in vertices:
        mod = gcd(*(abs(c) for k,c in row.items() if k>4 and freq[k]==1))
        require(mod > 1)
        layers[mod].append(row)
    require(len(layers) == 2)
    lifts = []
    for mod,rows in sorted(layers.items()):
        freq2 = Counter(k for r in rows for k in r if k>4)
        internal = {k for k,c in freq2.items() if c == 2}
        combined = list(balanced_components(rows,internal))
        require(len(combined)==1)
        lin,b = lift(combined[0],mod)
        hidden = {k:c for k,c in lin.items() if k>4}
        select = tuple(lin.get(j,0) for j in range(1,5))
        lifts.append((hidden,select,b))
    (x,u,b),(y,v,c) = lifts
    sign = next((s for s in (1,-1) if x == {k:s*t for k,t in y.items()}),None)
    require(sign is not None)
    a = [z-sign*w for z,w in zip(u,v)]
    rhs = b-sign*c
    if next((z for z in a if z),1)<0:
        a,rhs = [-v for v in a], -rhs
    keep = [j for j in range(16) if sum(a[k]*((j>>k)&1) for k in range(4))==rhs]
    return report(keep,'flow',vertices=len(vertices),shared=len(x),moduli=sorted(layers),
                  selector_equation=dict(coefficients=a,rhs=rhs))


def solve(clauses, mode='auto', cap=None):
    clauses = list(clauses)
    if mode in ('auto','flow'):
        try:
            ans = flow(clauses)
            if mode == 'flow' or ans['status'] != 'inconclusive':
                return ans
        except NoMatch:
            if mode == 'flow':
                return report(range(16), 'unrecognized')
    return projected(clauses,cap,separators=mode!="pairs",boundary=mode not in ("pairs","leaves"))


def dimacs(path):
    clauses, cur = [], []
    with open(path,encoding='utf-8') as fp:
        for line in fp:
            if not line.strip() or line.lstrip().startswith(('c','p')):
                continue
            for v in map(int,line.split()):
                if v == 0:
                    clauses.append(tuple(cur))
                    cur = []
                else:
                    cur.append(v)
    if cur:
        raise ValueError('Unterminated DIMACS clause')
    return clauses


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input')
    parser.add_argument('--mode',choices=('auto','flow','project','pairs','leaves'),default='auto')
    args=parser.parse_args()
    print(json.dumps(solve(dimacs(args.input),args.mode),indent=2))
