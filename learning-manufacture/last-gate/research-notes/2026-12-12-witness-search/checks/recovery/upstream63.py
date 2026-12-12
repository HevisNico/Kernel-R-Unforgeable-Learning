"""Public prefix selection by summing modular flows and lifting their totals.

Python 3.10+, standard library. Run without arguments for the finite tests.
Use --extended for the hypercube tests, or FILE.cnf [bound] for ordinary
DIMACS with variables 1..4 as the prefix bits. Optional bound caps the primes.
Use a JSON filename for a public list of components. A component has a
positive integer "modulus" and a list "terms". Each vertex term is
    [constant, {"hidden_bit_index": coefficient, ...}, [b0,b1,b2,b3]]
for the divergence c + a*x + b*j modulo the component modulus. The edge
variables cancel on summation. The four index bits are little endian.
Network constraints must genuinely be part of the instance. This tool
does not recognize arbitrary encodings inside an unannotated SAT input.
"""
from fractions import Fraction
from functools import lru_cache
from math import lcm, isqrt
from collections import defaultdict
import itertools
import json
import random
import sys


def row_basis(rows):
    """Sparse rational elimination. The minimum numbered column pivots first."""
    basis = {}
    for raw in rows:
        row = {key: Fraction(x) for key, x in raw.items() if x}
        while row:
            pivot = min(row)
            factor = row[pivot]
            if pivot not in basis:
                basis[pivot] = {k: v / factor for k, v in row.items()}
                break
            for k, v in basis[pivot].items():
                row[k] = row.get(k, 0) - v * factor
                if row[k] == 0:
                    del row[k]
    return basis


def bit_rank(rows):
    basis = {}
    for s in rows:
        while s:
            j = s.bit_length() - 1
            if j not in basis:
                basis[j] = s
                break
            s ^= basis[j]
    return len(basis)


def xor_bit(mask, index):
    return (mask & index).bit_count() & 1


def index_dot(coeff, j):
    return sum(c * ((j >> t) & 1) for t, c in enumerate(coeff))


def project(component):
    """Return one necessary integer equality, 'skip', or 'impossible'."""
    q = component['modulus']
    if not isinstance(q, int) or q <= 1:
        raise ValueError('The modulus must be an integer greater than one.')
    total, coeff = 0, {}
    for const, atoms, index in component['terms']:
        if len(index) != 4 or not all(type(v) is int
                                      for v in [const, *index, *atoms.values()]):
            raise ValueError('Every index has four bits and coefficients must be integers.')
        total += const
        for key, value in atoms.items():
            pos = int(key)
            if pos < 0:
                raise ValueError('Hidden bit indices must be nonnegative.')
            col = (0, pos)
            coeff[col] = coeff.get(col, 0) + value
        for i, value in enumerate(index):
            coeff[(1, i)] = coeff.get((1, i), 0) + value
    low = total + sum(min(0, v) for v in coeff.values())
    high = total + sum(max(0, v) for v in coeff.values())
    first, last = -((-low) // q), high // q
    if first > last:
        return 'impossible'
    if first < last:
        return 'skip'
    coeff[(2, 0)] = total - first*q
    return coeff


def trace_certificate(parities):
    """Build the rank-14 or rank-15 trace. Verify its moment dependence."""
    masks = [p[0] for p in parities[:2]]
    for m in range(1, 16):
        if bit_rank(masks + [m]) > len(masks):
            masks.append(m)
    columns = [65535] + [sum(((s >> k) & 1) << s for s in range(16))
                         for k in range(4)]
    def truth(m, value):
        return sum((xor_bit(m, s) == value) << s for s in range(16))
    t = truth(*parities[0])
    if len(parities) >= 2:
        u, v = truth(*parities[1]), truth(masks[2], 1)
        g = t & u
        gates = [g, g & v]
        expected = 14
    else:
        u, v = truth(masks[1], 1), truth(masks[2], 1)
        gates = [t & u, t & v, t & u & v]
        expected = 15
    columns.extend(gates)
    moments = [x & y for x, y in itertools.combinations_with_replacement(columns, 2)]
    rank = bit_rank(moments)
    exposed = [s for s in range(16) if bit_rank(moments + [1 << s]) == rank]
    relation = 65535 ^ t
    assert rank == expected
    assert all(xor_bit(w, relation) == 0 for w in moments)
    assert relation != 0
    return {'rank': rank, 'gate_truth_tables': gates, 'exposed': exposed,
            'dependence': relation, 'coordinate_masks': masks}


def choose(components):
    """Uses the public charges only. Returns no recommendation if inconclusive."""
    kept, skipped, empty = [], 0, False
    for component in components:
        eq = project(component)
        if eq == 'skip':
            skipped += 1
        elif eq == 'impossible':
            empty = True
        else:
            kept.append(eq)
    basis = row_basis(kept)
    tests = [row for (kind, _), row in basis.items() if kind == 1]
    empty |= (2, 0) in basis
    candidates = [s for s in range(16) if not empty and all(
        index_dot([row.get((1, i), 0) for i in range(4)], s)
        + row.get((2, 0), 0) == 0 for row in tests)]
    ans = {'kept': len(kept), 'skipped': skipped, 'rank_gain': len(tests),
           'candidates': candidates, 'delete_one': next(
               (s for s in range(16) if s not in candidates), None)}
    if not candidates:
        ans['status'] = 'no live prefix in this batch'
        return ans
    parities = []
    for m in range(1, 16):
        if len({xor_bit(m, s) for s in candidates}) != 1:
            continue
        if bit_rank([p[0] for p in parities] + [m]) > len(parities):
            parities.append((m, xor_bit(m, candidates[0])))
    assert len(parities) >= len(tests)
    ans.update(parities=parities, status='inconclusive' if len(candidates) == 16
               else 'safe deletion')
    if parities:
        ans['trace'] = trace_certificate(parities)
        assert set(candidates) <= set(ans['trace']['exposed'])
    return ans


# In the fixed public layout each entry is the label on the positive unit
# slot of a pinned charge bit. The corresponding negative slot is implicit.
ABSENT, PRESENT = (0, 1, 3, 4, 2), (1, 0, 3, 2, 4)


def visible_units(values, q):
    return [[(ABSENT, PRESENT)[(v >> j) & 1] for j in range((q-1).bit_length())]
            for v in values]


def decode_units(rows, q):
    out = []
    for row in rows:
        if len(row) != (q-1).bit_length():
            raise ValueError('Invalid number of unit slots.')
        value = sum((ABSENT, PRESENT).index(tuple(g)) << i for i, g in enumerate(row))
        if value >= q:
            raise ValueError('Expected canonical residues.')
        out.append(value)
    return out


def paired_inputs(public_p, public_q):
    n = len(public_p)
    if n == 0 or len(public_q) != n:
        raise ValueError('Invalid paired arrays.')
    out = []
    for second, raw in enumerate((public_p, public_q)):
        modulus = n + 16 + second
        c = decode_units(raw, modulus)
        terms = [[-v, {str(k): 1}, [-1,-2,-4,-8] if second and k == 0
                  else [0]*4] for k, v in enumerate(c)]
        out.append({'modulus': modulus, 'terms': terms})
    return out


def tests():
    rng = random.Random(1062)
    def random_rows(n, modulus, total):
        c = [rng.randrange(modulus) for _ in range(n-1)]
        return visible_units(c + [(total - sum(c)) % modulus], modulus)
    cases = 0
    for n in (128, 256, 1024):
        for i in range(16):
            b = rng.randint((n+2)//3, (2*n)//3 - 15)
            p, q = random_rows(n, n+16, b+i), random_rows(n, n+17, b)
            public = paired_inputs(p, q)
            for alone in public:
                assert choose([alone])['candidates'] == list(range(16))
            got = choose(public)
            assert got['candidates'] == [i] and got['delete_one'] != i
            assert got['rank_gain'] == 1 and got['trace']['rank'] == 14
            cases += 1
    print(cases, 'paired instances, all 16 true locations, public charge labels only.')
    # An unwrapped equation determining one bit yields the rank-15 case.
    for i in range(4):
        b = [int(i == t) for t in range(4)]
        got = choose([{'modulus': 3, 'terms': [[-1, {}, b]]}])
        assert got['trace']['rank'] == 15 and len(got['candidates']) == 8
    # A formula with a unique live index but full rational projection:
    # four clauses per bit enforce j_i = 1, using every sign pattern on x,y.
    # Each clause l1+l2+l3 = 1+u+v has its own two private slack bits.
    nets = []
    for t, (i, neg_x, neg_y) in enumerate(itertools.product(range(4), range(2), range(2))):
        atoms = {'0': 1-2*neg_x, '1': 1-2*neg_y,
                 str(2*t+2): -1, str(2*t+3): -1}
        nets.append({'modulus': 7, 'terms': [[neg_x+neg_y-1, atoms,
                     [int(a == i) for a in range(4)]]]})
    report = choose(nets)
    assert report['rank_gain'] == 0 and report['delete_one'] is None
    def possible(j, x, y):
        return all(any((c + atoms['0']*x + atoms['1']*y + index_dot(b, j) - u - v) % 7 == 0
                       for u, v in itertools.product(range(2), repeat=2))
                   for net in nets for c, atoms, b in net['terms'])
    assert [j for j in range(16) if any(possible(j, x, y) for x,y in
            itertools.product(range(2), repeat=2))] == [15]
    print('Four rank-15 cases passed. Unique prefix 15 survives the slack example alone,')
    print('while rational projection keeps all 16 and correctly abstains.')
    # Compare with exhaustive Boolean feasibility for small arbitrary networks.
    for _ in range(250):
        nets = [{'modulus': rng.randint(2, 20), 'terms': [[rng.randint(-8,8),
                 {str(k):rng.randint(-2,2) for k in range(3)},
                 [rng.randint(-2,2) for _ in range(4)]]]} for _ in range(rng.randint(1,5))]
        live = set()
        for j, x in itertools.product(range(16),range(8)):
            if all((c+sum(((x>>int(k))&1)*v for k,v in a.items())+index_dot(b,j))
                   % edge['modulus'] == 0 for edge in nets for c,a,b in edge['terms']):
                live.add(j)
        ans = choose(nets)
        assert live <= set(ans['candidates'])
        assert ans['delete_one'] not in live
    print('250 small network tests against exhaustive Boolean search passed.')


# Clause-only extraction. Variables 1..4 designate the four prefix bits.
# No wire labels or component boundaries enter this procedure.
@lru_cache(maxsize=8192)
def local_equations(width, allowed):
    """Integer basis from rational affine equations on a tiny truth table."""
    basis = row_basis([{k:1 for k in range(width) if v>>k & 1} | {width:1}
                       for v in allowed])
    out = []
    for free in range(width+1):
        if free in basis:
            continue
        vector = [Fraction(int(i == free)) for i in range(width+1)]
        for i in sorted(basis, reverse=True):
            vector[i] = -sum(val*vector[k] for k,val in basis[i].items() if k != i)
        factor = lcm(*(c.denominator for c in vector))
        out.append(tuple(int(factor*c) for c in vector))
    return tuple(out)


def affine_from_cnf(clauses):
    groups, keys = defaultdict(set), defaultdict(list)
    for clause in clauses:
        if not (1 <= len(clause) <= 3) or any(t == 0 for t in clause):
            raise ValueError('Expected clauses with one to three nonzero literals.')
        ids = tuple(sorted(abs(x) for x in clause))
        if len(set(ids)) != len(ids):
            raise ValueError('Remove repeated variables and tautologies first.')
        groups[ids].add(tuple(sorted(clause, key=abs)))
    scopes = set(groups)
    for ids in groups:
        if len(ids) == 3:
            for pair in itertools.combinations(ids, 2):
                keys[pair].append(ids)
    for triples in keys.values():
        for u, v in itertools.combinations(triples, 2):
            scopes.add(tuple(sorted(set(u+v))))
    rows = []
    seen = set()
    for ids in sorted(scopes, key=lambda ids: (len(ids), ids)):
        restrictions = []
        for width in range(1, min(len(ids),3)+1):
            for sub in itertools.combinations(ids, width):
                for clause in groups.get(sub, ()):
                    mask = sum(1 << ids.index(abs(x)) for x in clause)
                    bad = sum(1 << ids.index(-x) for x in clause if x < 0)
                    restrictions.append((mask,bad))
        allowed = tuple(v for v in range(1 << len(ids))
                        if all((v & mask) != bad for mask, bad in restrictions))
        for v in local_equations(len(ids), allowed):
            row = tuple((k,c) for k,c in zip(ids+(0,), v) if c)
            if row not in seen:
                seen.add(row)
                rows.append(row)
    return rows


def modular_rows(rows, p):
    """Largest-variable pivots give bases for every initial segment."""
    basis = {}
    for raw in rows:
        a = {k:v%p for k,v in raw if v%p}
        while a:
            lead = max(a)
            scale = a[lead]
            if lead not in basis:
                inv = pow(scale, -1, p)
                basis[lead] = {k:v*inv % p for k,v in a.items()}
                break
            for k, v in basis[lead].items():
                val = (a.get(k, 0) - scale*v) % p
                if val:
                    a[k] = val
                else:
                    a.pop(k, None)
    return basis


def primes_up_to(limit):
    return [p for p in range(2,limit+1)
            if all(p % q for q in range(2,isqrt(p)+1))]


def from_cnf(clauses, prime_bound=None):
    """Return a trace or abstain. prime_bound controls an optional shorter scan."""
    variables = max((abs(v) for c in clauses for v in c), default=4)
    if prime_bound is None:
        prime_bound = variables
    rows = affine_from_cnf(clauses)
    seen, derived, sources = {}, [], []
    for p in primes_up_to(prime_bound):
        for pivot, raw in modular_rows(rows,p).items():
            c = raw.get(0,0)
            a = tuple(sorted((k, v if 2*v <= p else v-p)
                             for k,v in raw.items() if k>4))
            b = tuple(v if 2*v <= p else v-p for v in
                      (raw.get(i,0) for i in range(1,5)))
            vals = [v for k,v in a] + list(b)
            low = c + sum(min(0,v) for v in vals)
            high = c + sum(max(0,v) for v in vals)
            first, last = -((-low)//p), high//p
            if first > last:
                return {'status':'no live prefix in this batch', 'candidates':[],
                        'delete_one':0}
            if first != last:
                continue
            rhs = p*first-c
            if a and a not in seen:
                seen[a] = (b, rhs, p)
                continue
            old, old_rhs, source = seen.get(a, ((0,0,0,0),0,None))
            diff = tuple(u-v for u,v in zip(b,old))
            delta = rhs-old_rhs
            if not any(diff) and not delta:
                continue
            # Integer equality diff*j = delta, encoded without wrap for choose().
            size = 1+abs(delta)+sum(abs(v) for v in diff)
            derived.append({'modulus':max(size,2), 'terms':[[-delta,{},diff]]})
            sources.append({'primes':[source,p], 'shared_terms':len(a),
                            'earlier_rhs':old_rhs, 'later_rhs':rhs,
                            'index_coefficients':diff, 'rhs':delta})
    result = choose(derived)
    result['input_variables'] = variables
    result['input_clauses'] = len(clauses)
    result['affine_rows'] = len(rows)
    result['prime_bound'] = prime_bound
    result['sample_derivations'] = sources[:4]
    return result


# A generator of plain 3-CNF tests, entirely separate from the extractor.
class Formula:
    def __init__(self, n):
        self.n, self.clauses = n, []
    def fresh(self):
        self.n += 1
        return self.n
    def fixed(self, b):
        a = self.fresh()
        self.clauses.append((a if b else -a,))
        return a
    def word(self, length, value=None):
        return [self.fresh() if value is None else self.fixed(value >> k & 1)
                for k in range(length)]
    def table(self, x, y, op):
        assert x != y
        z = self.fresh()
        for a,b,c in itertools.product((0,1), repeat=3):
            if op(a,b) != c:
                self.clauses.append(tuple(-v if d else v
                                          for v,d in zip((x,y,z),(a,b,c))))
        return z
    def half(self, x, y):
        return self.table(x,y,lambda a,b:a^b), self.table(x,y,lambda a,b:a&b)
    def add(self, x, y):
        out, carry = [], None
        for i in range(max(len(x), len(y))):
            terms = [z[i] for z in (x,y) if i < len(z)]
            if carry is not None:
                terms.append(carry)
            if len(terms) == 1:
                out.append(terms[0])
                carry = None
            else:
                s, carry = self.half(*terms[:2])
                if len(terms) == 3:
                    s, c = self.half(s, terms[2])
                    carry = self.table(carry, c, lambda a,b:a+b)
                out.append(s)
        if carry is not None:
            out.append(carry)
        return out
    def multiple(self, modulus, width):
        # Distinct coordinates at each half adder. Copies are constrained equal.
        q = self.word(width)
        parts = []
        for k in range(modulus.bit_length()):
            if (modulus >> k) & 1:
                part = self.word(k,0) + self.word(width)
                for v,w in zip(q, part[k:]):
                    self.equal_bit(v,w)
                parts.append(part)
        return self.sum_words(parts)
    def sum_words(self, parts):
        while len(parts) > 1:
            parts = [self.add(parts[i],parts[i+1]) for i in range(0,len(parts)-1,2)] + (
                     [parts[-1]] if len(parts)%2 else [])
        return parts[0]
    def equal_bit(self, x,y):
        if x == y:
            return
        aux = self.fresh()
        for sign in (-1,1):
            self.clauses += [(x,-y,sign*aux), (-x,y,sign*aux)]
    def equal(self, a, b):
        for x,y in zip(a,b):
            self.equal_bit(x,y)
        for t in a[len(b):] + b[len(a):]:
            self.clauses.append((-t,))


def paired_cnf(n, p, q, b, j, seed=2, edges=None):
    """Compose the two flow networks as a 3-CNF, leaving j as a witness.
    The parameter j is used only to generate the public charge sums.
    """
    assert p>n+15 and q>n+15 and p!=q and 0<=b<=b+15<=n
    f = Formula(n+4)
    rng = random.Random(seed)
    if edges is None:
        edges = [(v, (v+1)%n) for v in range(n)]
    for layer, modulus in enumerate((p,q)):
        w = (modulus-1).bit_length()
        charges = [rng.randrange(modulus) for _ in range(n-1)]
        charges.append((b+(0 if layer else j)-sum(charges)) % modulus)
        incoming, outgoing = [[] for _ in range(n)], [[] for _ in range(n)]
        for u,v in edges:
            y = f.word(w)
            outgoing[u].append(y)
            incoming[v].append(y)
        for v,c in enumerate(charges):
            width = (len(outgoing[v])+len(incoming[v])+3).bit_length()
            a = outgoing[v]+[f.word(w,c),f.multiple(modulus,width)]
            if layer and v==0:
                a.append([1,2,3,4])
            h = incoming[v]+[[5+v],f.multiple(modulus,width)]
            f.equal(f.sum_words(a),f.sum_words(h))
    rng.shuffle(f.clauses)
    return f.clauses


def weak_instance():
    # The six binary clauses with the leading j literal removed give
    # implication paths x -> not x and not x -> x.
    pairs = [(-5,6),(-6,7),(-7,-5),(5,8),(-8,9),(-9,5)]
    return [(v,*pair) for v in range(1,5) for pair in pairs]


def cnf_tests():
    clauses = paired_cnf(16, 37, 41, 1, 11)
    r = from_cnf(clauses, 43)
    assert r['candidates'] == [11] and r['trace']['rank'] == 14, r
    print('Shuffled ordinary CNF, no flow labels:', json.dumps(r,sort_keys=True))
    for p in (37,41):
        basis = modular_rows(affine_from_cnf(clauses),p)
        row = basis[20]
        assert all(row.get(v,0)==1 for v in range(5,21))
    weak = weak_instance()
    live = {z & 15 for z in range(512) if all(
        any(bool(z >> (abs(l)-1) & 1) == (l>0) for l in clause)
        for clause in weak)}
    assert live == {15}
    ans = from_cnf(weak, 43)
    assert ans['candidates'] == list(range(16)) and ans['affine_rows'] == 0
    print('24-clause counterexample verified by exhaustive enumeration of 512 assignments.')


def read_dimacs(path):
    clauses, cur = [], []
    with open(path,encoding='utf-8') as f:
        for line in f:
            if not line.strip() or line.lstrip().startswith(('c','p','%')):
                continue
            for token in line.split():
                v = int(token)
                if v:
                    cur.append(v)
                else:
                    clauses.append(tuple(cur))
                    cur = []
    if cur:
        raise ValueError('Missing terminating 0.')
    return clauses

def fresh_variables(clauses):
    """Keep 1..4 reserved even if a prefix bit is absent from the clauses."""
    largest = max((abs(x) for c in clauses for x in c), default=0)
    return itertools.count(max(4, largest) + 1)


def mask_formula(clauses, length=3):
    """Wrap three-distinct-literal clauses. Original variable numbers are kept."""
    if length < 3:
        raise ValueError('Each arm must have length at least 3.')
    numbers = fresh_variables(clauses)
    out, guards = [], []
    for clause in clauses:
        if len(set(map(abs, clause))) != 3:
            raise ValueError('Need three distinct variables in each clause.')
        t = [next(numbers) for i in range(3)]
        out.append(tuple(-v for v in t))
        for literal, ti in zip(clause, t):
            h, x = next(numbers), next(numbers)
            guards.append(h)
            out.append((literal, ti, h))
            for start in (x, -x):
                path = [start]+[next(numbers) for _ in range(length-1)]+[-start]
                for a,b in zip(path,path[1:]):
                    out.append((-h,-a,b))
    return out, guards


def probe_guards(clauses):
    """Find single-bit forces by binary implications after pinning one bit.
    This separate test is deliberately not part of the affine scan.
    """
    bypin = defaultdict(list)
    for c in clauses:
        if len(c)==3:
            for literal in c:
                bypin[-literal].append(tuple(t for t in c if t!=literal))
    forced = set()
    for pin, pairs in bypin.items():
        edges = defaultdict(set)
        for a,b in pairs:
            edges[-a].add(b)
            edges[-b].add(a)
        def reaches(src, dest):
            q, visited = [src], {src}
            while q:
                for nxt in edges.get(q.pop(), ()):
                    if nxt==dest:
                        return True
                    if nxt not in visited:
                        q.append(nxt)
                        visited.add(nxt)
            return False
        for v in list(edges):
            if -v in edges and reaches(v,-v) and reaches(-v,v):
                forced.add(-pin)
                break
    return forced


def simplify_with_forces(clauses, forced):
    """Apply certified pins then resolve private selectors by bounded elimination."""
    if any(-l in forced for l in forced):
        raise ValueError('Inconsistent pins.')
    rem = {tuple(sorted((l for l in c if -l not in forced),key=abs))
           for c in clauses if not any(l in forced for l in c)}
    while True:
        where = defaultdict(list)
        for c in rem:
            for lit in c:
                where[lit].append(c)
        changed = False
        for var in sorted({abs(k) for k in where},reverse=True):
            if var<=4:
                continue
            a,b = where[var],where[-var]
            if not (a or b):
                continue
            if not a or not b:
                rem.difference_update(a+b)
            elif len(a)==len(b)==1:
                resolvent = (set(a[0])|set(b[0]))-{var,-var}
                if len(resolvent)>3:
                    continue
                rem.difference_update(a+b)
                if not any(-l in resolvent for l in resolvent):
                    rem.add(tuple(sorted(resolvent,key=abs)))
            else:
                continue
            changed = True
            break
        if not changed:
            break
    rem.update((l,) for l in forced if abs(l)<=4)
    if () in rem:
        raise ValueError('Contradiction after simplification.')
    return sorted(rem)


def check_mask():
    base = [(k, 5*a, 6*b) for k,a,b in itertools.product(range(1,5),(-1,1),(-1,1))]
    assert from_cnf(base, 43)['candidates'] == [15]
    for length in (3,7):
        masked, guards = mask_formula(base, length)
        r = from_cnf(masked, 43)
        assert not r['affine_rows'] and r['candidates']==list(range(16))
        found = probe_guards(masked)
        assert all(-v in found for v in guards)
        restored = simplify_with_forces(masked, found)
        assert from_cnf(restored,43)['candidates']==[15]
        print('Mask length', length, 'clauses',len(masked),'affine rows', r['affine_rows'],
              'forced guards recovered',len(guards), 'index after simplification 15.')
    assert probe_guards(weak_instance()) == {1,2,3,4}


# A fixed three-literal gadget. Its properties are checked directly below.
GUARD = [
 (1,3,7),(-1,6,7),(3,5,6),(2,-5,6),(1,8,-9),(-1,3,-9),
 (5,7,-8),(-1,-7,8),(-2,8,-9),(-3,8,-9),(1,4,6),(-5,6,-8),
 (4,-8,-9),(-2,-6,9),(-3,5,-8),(3,-5,9),(-1,-3,8),(3,-6,8),
 (1,3,-4),(-6,7,-9),(-3,7,-9),(1,-2,-3),(-3,-5,7),(-1,-4,5),
 (4,-7,-9),(-5,-6,9),(-4,7,8),(2,4,8),(1,-6,-8),(1,6,9),
 (4,-5,9),(1,2,9),(-4,6,8),(1,-4,-7),(-2,4,6),(2,-5,7),
 (-4,-5,6),(1,-5,8),(2,-6,7),(-1,-5,9),(-3,4,8),(-1,5,7),
 (5,-7,9),(3,-6,9),(-2,3,7),(-2,7,9),(-2,3,-6),(3,-4,7),
 (3,6,7),(-1,3,-6),(-1,2,-7),(-4,5,-7),(4,6,-9),(5,-8,9)]


def wrap(clauses):
    """Preserve exactly the projection onto the old variables."""
    fresh = fresh_variables(clauses)
    out = []
    def new_guard():
        names = [0]+[next(fresh) for _ in range(9)]
        for clause in GUARD:
            out.append(tuple(names[abs(l)] if l>0 else -names[-l] for l in clause))
        return names[1]
    old = sorted({abs(l) for c in clauses for l in c})
    for clause in clauses:
        if len(clause)!=3 or len(set(map(abs,clause)))!=3:
            raise ValueError('Three distinct variables required.')
        t = [next(fresh) for _ in range(3)]
        out.append(tuple(-v for v in t))
        for literal, ti in zip(clause,t):
            out.append((literal,ti,-new_guard()))
    # Redundant true clauses keep both signs of each original variable frequent.
    for v in old:
        for literal in [v,v,-v,-v]:
            out.append((literal,new_guard(),new_guard()))
    return out


def check_prefix_reservation():
    # A missing prefix bit must stay free under both encodings.
    for missing in range(1, 5):
        clause = tuple(i for i in range(1, 5) if i != missing)
        for encoded in (mask_formula([clause])[0], wrap([clause])):
            used = {abs(lit) for c in encoded for lit in c}
            assert used.intersection(range(1, 5)) == set(clause)
    assert wrap([]) == [] and mask_formula([]) == ([], [])


def check_guard():
    solutions = [s for s in range(512) if all(
        any(bool(s >> (abs(l)-1) & 1) == (l>0) for l in c) for c in GUARD)]
    assert solutions == [511]
    assert not affine_from_cnf(GUARD) and not probe_guards(GUARD)
    assert all(sum(l in c for c in GUARD)>=2 for i in range(1,10) for l in (i,-i))
    assert from_cnf(GUARD,43)['candidates'] == list(range(16))
    assert len(simplify_with_forces(GUARD,set()))==54
    # Truth table of a single wrapped clause after the witnesses force h=1.
    for lits in itertools.product((0,1), repeat=3):
        extension = any(not all(t) and all(a or b for a,b in zip(lits,t))
                        for t in itertools.product((0,1), repeat=3))
        assert extension == any(lits)
    base = [(k,5*a,6*b) for k,a,b in itertools.product(range(1,5),(-1,1),(-1,1))]
    guarded = wrap(base)
    assert not affine_from_cnf(guarded) and not probe_guards(guarded)
    assert len(simplify_with_forces(guarded,set())) == len(guarded)
    assert from_cnf(guarded,43)['candidates'] == list(range(16))
    print('Guard verified on 512 assignments. Combined method returns no deletion on',
          len(guarded),'clauses preserving the unique live prefix 15.')


def extended_tests():
    for n,p,q,b,j in [(16,37,41,0,0),(16,37,41,1,15),(64,83,89,22,9)]:
        cube = [(a,a^(1<<t)) for a in range(n) for t in range(n.bit_length()-1)
                if not (a>>t)&1]
        cs = paired_cnf(n,p,q,b,j,seed=835+j,edges=cube)
        ans = from_cnf(cs,q+2)
        print('Hypercube', n, 'vertices', json.dumps(ans,sort_keys=True))
        assert ans['candidates']==[j] and ans['trace']['rank']==14


if __name__ == '__main__':
    if not __debug__ and sys.argv[1:] in ([], ['--extended']):
        raise SystemExit('Enable assertions to run the finite checks.')
    if len(sys.argv) == 1:
        tests()
        cnf_tests()
        check_mask()
        check_prefix_reservation()
        check_guard()
    elif sys.argv[1] == '--extended':
        extended_tests()
    elif sys.argv[1].endswith('.cnf'):
        args = [v for v in sys.argv[2:] if v != '--probe']
        bound = int(args[0]) if args else None
        formula = read_dimacs(sys.argv[1])
        if '--probe' in sys.argv:
            try:
                formula = simplify_with_forces(formula, probe_guards(formula))
            except ValueError as exc:
                if str(exc) not in ('Inconsistent pins.', 'Contradiction after simplification.'):
                    raise
                print(json.dumps({'status':'no live prefix in this batch',
                                  'candidates':[], 'delete_one':0}))
                sys.exit(0)
        print(json.dumps(from_cnf(formula, bound), indent=2))
    else:
        with open(sys.argv[1], encoding='utf-8') as f:
            data = json.load(f)
        print(json.dumps(choose(data['components']), indent=2))
