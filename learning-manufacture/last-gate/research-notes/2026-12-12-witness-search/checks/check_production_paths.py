"""Finite checks for Production paths at a substitution that changes the answer.
Python 3.10+ and the standard library. Run without -O.
"""
from collections import Counter
from itertools import product
from math import comb
from random import Random


def bits(x):
    while x:
        v = x & -x
        yield v.bit_length()-1
        x ^= v


def rank(vectors):
    basis = {}
    for v in vectors:
        while v:
            k = v.bit_length()-1
            if k not in basis:
                basis[k] = v
                break
            v ^= basis[k]
    return len(basis)


def anf(values):
    out = list(values)
    n = len(out).bit_length()-1
    assert len(out) == 1 << n
    for j in range(n):
        for x in range(len(out)):
            if x >> j & 1:
                out[x] ^= out[x ^ (1 << j)]
    return {i for i, v in enumerate(out) if v}


def weighted_terms():
    # Section 2, including coefficient tests on the same row as the core.
    # Enumerate every binary product on four names, every anchor, and Boolean
    # coefficient of degree <=1. Work with all 16 sets of imposed rows.
    n = 4
    full = (1 << n)-1
    cases = surviving = common = 0
    for state in product((-1,0,1), repeat=n):
        core = sum(1 << i for i,v in enumerate(state) if v >= 0)
        want = sum(1 << i for i,v in enumerate(state) if v == 1)
        for anchor in range(1 << n):
            B = core & (anchor ^ want)
            for form in range(1 << (n+1)):
                def val(x):
                    return int(not ((x ^ want) & core)) * (
                        ((x & form).bit_count() ^ (form >> n)) & 1)
                coeff = anf(val(x ^ anchor) for x in range(1 << n))
                for a in coeff:
                    assert B & ~a == 0
                    assert (a & ~core).bit_count() <= 1
                for imposed in range(1 << n):
                    left = {a for a in coeff if not a & imposed}
                    if imposed & B:
                        assert not left
                    # Re-evaluate the entire restricted truth table and
                    # invert it independently on a deterministic subsample.
                    if (form + 3*imposed + anchor) % 17 == 0:
                        assert left == anf(val((x & ~imposed) ^ anchor)
                                           for x in range(1 << n))
                    surviving += bool(left)
                    cases += 1
                for x in range(1 << n):
                    if (x ^ want) & B:
                        diff = x ^ anchor
                        assert not any(a & ~diff == 0 for a in coeff)
                        common += 1
    print("Weighted terms:",cases,"restrictions,",surviving,"nonzero,",common,"common failures")


def ternary_products():
    # An anchored one-hot tensor coefficient has a unique nonanchor colour
    # on every row in the support. Test local products in a ternary alphabet.
    count = 0
    for anchor in range(3):
        others = [x for x in range(3) if x != anchor]
        for test, h in product(range(1,7),range(8)):
            f = test & h
            c = (f >> anchor) & 1
            active = [x for x in others if ((f >> x) & 1) ^ c]
            if not (test >> anchor) & 1:
                assert not c
                assert all((test >> x) & 1 for x in active)
            for x in range(3):
                assert (c ^ (x in active)) == ((f >> x) & 1)
                count += 1
    print("Ternary self-overlap:",count,"anchored row evaluations")


def evaluate(gates, n, x):
    w = [(x>>i)&1 for i in range(n)]
    for op,a,b in gates:
        if op == 'A':
            w.append(w[a]&w[b])
        elif op == 'X':
            w.append(w[a]^w[b])
        else:
            w.append(1^w[a])
    return w[-1]


def histories(gates,n):
    # The variable index, not its number of uses, sets expansion order.
    def rec(live, selected, choices, reused):
        if live < 1<<n:
            yield live,selected,choices,reused
            return
        i = live.bit_length()-1
        live ^= 1<<i
        op,a,b = gates[i-n]
        branches = [(a,b)] if op=='A' else ([(a,),(b,)] if op=='X' else [(a,),()])
        for children in branches:
            nxt = live
            share = reused
            for k in children:
                share |= bool(nxt & (1<<k))
                nxt |= 1<<k
            assert i not in selected
            yield from rec(nxt,{**selected,i:children},choices+(op!='A'),share)
    yield from rec(1<<(n+len(gates)-1),{},0,False)


def check_graph(gates,n,low,history):
    mon,selected,choices,reused = history
    W = mon & ~low
    def scalar(i):
        return i<n and bool(low >> i & 1)
    joins = set()
    products = set()
    for i,children in selected.items():
        if gates[i-n][0]=='A':
            products.add(i)
            if not any(map(scalar,children)):
                joins.add(i)
    assert W.bit_count() <= len(joins)+1
    lengths = [0]*n+[None]*len(gates)
    for i in sorted(selected):
        if i in joins:
            lengths[i] = 0
        else:
            lengths[i] = int(i in products)+max((lengths[v] for v in selected[i]
                                                if not scalar(v)),default=0)
    p = max(x or 0 for x in lengths)
    assert mon.bit_count() <= len(joins)+1+(2*len(joins)+1)*(2*p+1)
    # Check that every expanded AND except at most one supplies a later AND.
    parents = {i:set() for i in selected}
    for i,children in selected.items():
        for v in children:
            if v>=n:
                parents[v].add(i)
    supplies = set()
    for i in sorted(selected,reverse=True):
        if any(j in products or j in supplies for j in parents[i]):
            supplies.add(i)
    assert len(products-supplies)<=1
    assert choices == len(selected)-len(products)
    return int(reused)


def test_dags():
    rng = Random(1608)
    circuits = checks = sharing = kept = 0
    def examples():
        # All three-gate circuits over two source bits, allowing repeated
        # operands, both input orders, and unary negation.
        opts = lambda i: ([(g,a,b) for g in ('A','X') for a in range(i)
                           for b in range(i)] + [('N',a,a) for a in range(i)])
        for gates in product(opts(2),opts(3),opts(4)):
            yield 2,gates,range(4)
        for _ in range(240):
            n = 6
            gates = [(rng.choice('AAXXN'),rng.randrange(i),rng.randrange(i))
                     for i in range(n,n+15)]
            yield n,gates,[rng.randrange(1<<n) for _ in range(4)]
    for n,gates,lowsets in examples():
        truth = anf(evaluate(gates,n,x) for x in range(1<<n))
        branches = list(histories(gates,n))
        mult = Counter(h[0] for h in branches)
        assert truth == {x for x,m in mult.items() if m%2}
        active = [h for h in branches if h[0] in truth]
        if active:
            assert len(active) <= 1<<max(h[2] for h in active)
        kept += len(active)
        for low in lowsets:
            for h in branches:
                sharing += check_graph(gates,n,low,h)
                checks += 1
        circuits += 1
    print("Reverse expansion:",circuits,"circuits,",checks,"histories with labels,",
          sharing,"with reuse,",kept,"histories ending at nonzero coefficients")


def products_of_sums():
    trials = 0
    for r in range(1,9):
        n = 1<<r
        perm = [1<<(n-1-i) for i in range(n)]
        assert rank(perm)==n
        # Restrict a weighted product to random extra formal letters.
        rng = Random(1463+r)
        for _ in range(12):
            b = rng.randrange(min(3,r)+1)
            raw = [tuple(rng.sample(range(2*r+2),rng.randint(0,b))) for _ in range(7)]
            terms = [sum(1<<i for i in t) for t in raw]
            extra = rng.randrange(4)
            xmask,ymask = rng.randrange(n),rng.randrange(n)
            xwant,ywant = xmask & rng.randrange(n),ymask & rng.randrange(n)
            rows = []
            yp = sum(1<<y for y in range(n) if (y & ymask)==ywant)
            for x in range(n):
                ytruth = 0
                if x & xmask == xwant:
                    for m in terms:
                        if m & (n-1) & ~x or (m>>(2*r)) & ~extra:
                            continue
                        ym = (m>>r) & (n-1)
                        ytruth ^= sum(1<<y for y in range(n) if y & ym == ym)
                rows.append(ytruth & yp)
            assert rank(rows) <= sum(comb(r,i) for i in range(b+1))
            trials += 1
    print("Products of sums: full ranks 2 through 256,",trials,"weighted restrictions")


def joint_control():
    # Build serial and block products, with every factor x_i XOR y_i.
    # This verifies the structural counts, without inferring the promised
    # nonrepresentability of a signal from a small circuit.
    trials = 0
    for blocks in range(2,7):
        for length in range(2,8):
            r = 2*blocks*length
            gates = [('X',i,r+i) for i in range(r)]
            sizes = {2*r+i:1 for i in range(r)}
            def pair(a,b):
                k = 2*r+len(gates)
                gates.append(('A',a,b))
                sizes[k] = sizes[a]+sizes[b]
                return k
            def chain(start,stop):
                v = 2*r+start
                for j in range(start+1,stop):
                    v = pair(v,2*r+j)
                return v
            left = chain(0,r//2)
            tails = [chain(j,j+length) for j in range(r//2,r,length)]
            joins = []
            for v in tails:
                assert min(sizes[left],sizes[v]) >= length
                left = pair(left,v)
                joins.append(left)
            assert sizes[left] == r and len(gates)==2*r-1
            assert len(joins) == blocks
            assert all(any(k in operands for op,*operands in gates if op=='A')
                       for k in joins[:-1])
            assert evaluate(gates,2*r,(1<<r)-1)==1
            for i in range(r):
                assert evaluate(gates,2*r,((1<<r)-1) ^ (1<<i))==0
            trials += 1
    print("Combined serial and block control:",trials,"DAGs")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions (no -O).")
    weighted_terms()
    ternary_products()
    test_dags()
    products_of_sums()
    joint_control()
    print("All finite checks passed.")
