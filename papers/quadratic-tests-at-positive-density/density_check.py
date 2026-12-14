"""Exact finite checks for Quadratic tests at the degree bound.

Run with Python 3.10 or later. Each check raises on failure even under -O.
None of these finite enumerations replaces an asymptotic probability estimate.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial
from random import Random


def require(value):
    if not value:
        raise AssertionError("finite check failed")


def p_bound(z, order):
    # Taylor bound for 1-exp(-z), upper for odd and lower for even orders.
    return sum((-1)**(j+1) * z**j / factorial(j) for j in range(1, order+1))


def response(p, g, b):
    return (1 - (1-p)*(1-p*p)**(g-1))**(b-1)


def baseline_certificates():
    """Keep the original examples as regression tests for the recurrence and count."""
    scale = 10**10
    for b, c, lam, steps in [(3, F(217, 1000), F(1305, 1000), 195),
                             (4, F(19, 100), F(1521, 1000), 182)]:
        require(2*b*c < lam < b-1)
        x = F(1)
        upper = {}
        for step in range(1, steps+1):
            p = p_bound(lam*x, 19)
            require(0 <= p <= 1)
            value = response(p, 3, b)
            rounded = -((-scale * value.numerator) // value.denominator)
            x = F(rounded, scale)
            require(value <= x < value + F(1, scale))
            upper[step] = rounded
        require(upper[steps] < scale // 1000 and lam + 2*lam**2/1000 < 2)
        print(f"{b} products, lambda = {lam}, upper iterates")
        for j in (20, 100, 160, 180, steps):
            print(f"  u[{j}] = {upper[j]}/{scale}")
    # Show that the same sufficient condition cannot pass at c = 0.191.
    t = F(71, 100)
    lower = p_bound(8 * F(191, 1000) * t, 20)
    require(0 < lower < 1 and response(lower, 3, 4) > t)
    print("At c = 191/1000 the recursion preserves [71/100, 1].")
    for b, c in ((3, F(284, 1000)), (4, F(288, 1000))):
        p = p_bound(2*b*c, 19)
        require(0 < p < 1 and 12*c*c > 1 - (1-p*p)**3)
        print(f"Occupied monomial obstruction for b = {b} at c = {c}.")


def ceildiv(x, y):
    return -(-x // y)


def taylor(a, d, order):
    """Return integers N, D with N/D = sum_{i=1}^order (-1)^(i+1) (a/d)^i/i!."""
    num, den = 1, 1
    for i in range(order, 1, -1):
        den *= i*d
        num = den - a*num
    return a*num, d*den


def bounds(z, order=24):
    """Enclose 1-exp(-z). An even order gives a lower bound."""
    require(z >= 0 and order >= 2 and order % 2 == 0)
    a, d = z.numerator, z.denominator
    lo, hi = F(*taylor(a, d, order)), F(*taylor(a, d, order+1))
    # Use a second evaluation of the Taylor polynomial to check Horner's rule.
    require(lo == p_bound(z, order))
    require(hi-lo == z**(order+1)/factorial(order+1))
    return lo, hi


def format_interval(x, digits=14):
    # Decimal interval obtained by rounding the two endpoints outwards.
    scale = 10**digits

    def show(k):
        a, b = divmod(abs(k), scale)
        return ("-" if k < 0 else "") + f"{a}.{b:0{digits}d}"

    lo, hi = x
    require(lo <= hi)
    return f"[{show(lo*scale//1)}, {show(-((-hi)*scale//1))}]"


def iterate(b, c, lam):
    require(2*b*c < lam < b-1 and lam + 2*lam**2/1000 < 2)
    scale = 10**14
    u = scale
    d = lam.denominator * scale
    # p and u are integers in units of 1/scale. The numerator a below
    # has denominator scale**5 before taking the (b-1)-st power.
    denom = scale**(5*(b-1)-1)
    for j in range(1, 100001):
        pn, pd = taylor(lam.numerator*u, d, 19)
        p = ceildiv(pn*scale, pd)
        require(0 <= p <= scale)
        a = scale**5 - (scale-p)*(scale**2-p**2)**2
        u = ceildiv(a**(b-1), denom)
        if j == 1:
            require(F(p-1, scale) < p_bound(lam, 19) <= F(p, scale))
        if u <= scale//1000:
            require((j, u) == ((14435, 7118070411) if b == 3 else (7540, 113374578)))
            print(f"b={b}, c={decimal(c, 7)}, lambda={decimal(lam, 7)}, u[{j}]={u}/{scale}")
            return
    raise ArithmeticError("no entry into the contracting interval")


def expected_copies_removed(k, s):
    # E[(Bin(k, s)-1)_+]. Increasing in s.
    return k*s - 1 + (1-s)**k


def mass(b, i, q, p):
    return comb(b, i) * q**i * p**(b-i)


def duplicate(b, c, order=24):
    """Outward intervals for the deficit, D_PP, D_PM and Delta_dup."""
    z = 2*b*c
    pl, ph = bounds(z, order)
    ql, qh = 1-ph, 1-pl
    sl, sh = (1-ph**2)**2, (1-pl**2)**2
    require(0 < pl <= ph < 1 and pl-z*qh > 0)

    # Each binomial mass is a product of positive factors. Bound the
    # factors separately, reversing the endpoint in r = p - z*q.
    def evaluate(p, q, s, other):
        pp = 12*c**2*sum(
            mass(b, i, q, p)*mass(b, j, q, p)*expected_copies_removed(i*j, s)
            for i in range(1, b+1) for j in range(1, b+1))
        pm = 12*c*(p-z*other)*expected_copies_removed(b, q*s)
        return pp, pm

    ppl, pml = evaluate(pl, ql, sl, qh)
    pph, pmh = evaluate(ph, qh, sh, ql)
    xl, xh = 1-(1-pl**2)**3, 1-(1-ph**2)**3
    return ((xl-12*c*c, xh-12*c*c), (ppl, pph), (pml, pmh),
            (12*c*c+ppl+pml-xh, 12*c*c+pph+pmh-xl))


def decimal(x, k):
    scaled = x * 10**k
    require(scaled.denominator == 1 and 0 <= x < 10)
    n = scaled.numerator
    return f"{n//10**k}.{n%10**k:0{k}d}"


def recursion_limit(b, x_left, x_right, low, high):
    """Bracket the unique positive zero of x F'(x) - F(x)."""
    def data(x):
        pl, ph = bounds(x)
        al = 1 - (1-pl)*(1-pl*pl)**2
        ah = 1 - (1-ph)*(1-ph*ph)**2
        dl = (1-ph)**3 * (1+pl) * (1+5*pl)
        dh = (1-pl)**3 * (1+ph) * (1+5*ph)
        return (al**(b-1), ah**(b-1),
                (b-1)*x*dl - ah, (b-1)*x*dh - al)
    f_left, _, sign_left, _ = data(x_left)
    _, f_right, _, sign_right = data(x_right)
    require(x_left < x_right and sign_left > 0 and sign_right < 0)
    bracket = x_left/(2*b*f_right), x_right/(2*b*f_left)
    require(low < bracket[0] <= bracket[1] < high and 2*b*high < b-1)
    require(bracket[0]*10**16//1 == bracket[1]*10**16//1)
    print(f"b={b}, recursion boundary {format_interval(bracket, 16)}")


def extra_savings(b, c):
    """Every returned saving is a lower bound. Counts use binom(n,4) as unit."""
    mu = 2*b*c
    pl, ph = bounds(mu)
    ql, qh = 1-ph, 1-pl
    sl = (1-ph**2)**2
    rl, rh = pl-mu*qh, ph-mu*ql
    require(0 < pl <= ph < 1 and 0 < rl <= rh < 1)
    hit = [1-(1-sl)**i for i in range(b+1)]
    a = [1-(1-ql*v)**(b-1) for v in hit]
    # Restrict expansions to edges of multiplicity 2 or 3.
    h = [ql*((mu*t)**2/2 + (mu*t)**3/6) for t in a]
    require(all(0 <= v <= rl for v in h))
    pm = 12*c*sum(mass(b, i, ql, pl)*hit[i]*h[i] for i in range(1, b+1))
    mm = 3*sl*h[1]*(2*rl-h[1])
    # Upper bounds on the probabilities of an active, uncovered partition
    # when another partition of this four-set is active.
    weights = [mass(b-1, i, qh, ph) for i in range(b)]
    un_pp = (mu*qh)**2 * sum(
        weights[i]*weights[j]*(1-sl)**((1+i)*(1+j)-1)
        for i in range(b) for j in range(b))
    un_pm = 2*mu*qh * sum(
        weights[i]*(1-sl)**i*(rh-h[i+1]) for i in range(b))
    un_mm = (rh-h[1])**2
    w = pl**2 - un_pp - un_pm - un_mm
    require(0 < w < 1)
    mixed = 3*(1-ph**2)*w**2 + w**3
    return pm, mm, mixed


def recursion_certificates():
    for b, c, lam in [(3, F("0.2175834"), F("1.3055005")),
                      (4, F("0.1901824"), F("1.5214595"))]:
        iterate(b, c, lam)
    recursion_limit(3, F("0.8495754760328969162"), F("0.8495754760328969163"),
                    F("0.2175834319639756"), F("0.2175834319639757"))
    recursion_limit(4, F("1.0889162359061845575"), F("1.0889162359061845576"),
                    F("0.1901824712685231"), F("0.1901824712685232"))


def quartic_certificates():
    for b, c in [(3, F("0.282766")), (4, F("0.287643"))]:
        before, pp, pm, delta = duplicate(b, c)
        print(f"b={b}, c={decimal(c, 6)}")
        print("  deficit of the occupancy count", format_interval(before))
        print("  private/private saving", format_interval(pp))
        print("  private/multiple saving", format_interval(pm))
        print("  resulting surplus", format_interval(delta))
        require(before[0] > max(pp[1], pm[1]))
        require(delta[0] > (F('0.0000016779') if b == 3 else F('0.0000020231')))

    for b, c in [(3, F("0.282630")), (4, F("0.287640"))]:
        d = duplicate(b, c)[-1]
        pm, mm, mixed = extra_savings(b, c)
        surplus_lower = d[0] + pm + mm + mixed
        require(d[1] < 0 < surplus_lower)
        print(f"b={b}, c={decimal(c, 6)}")
        print("  after duplicate removal", format_interval(d))
        print("  additional savings and final surplus (lower bounds)")
        for label, y in [("private/multiple", pm), ("multiple/multiple", mm),
                        ("several active partitions", mixed), ("surplus", surplus_lower)]:
            print(f"    {label}: {decimal(F(y*10**14//1, 10**14), 14)}")
        require(surplus_lower > (F("0.0000049480") if b == 3 else F("0.0000021315")))


def binary_rank(vectors):
    basis = {}
    for v in vectors:
        while v:
            lead = v.bit_length()
            if lead not in basis:
                basis[lead] = v
                break
            v ^= basis[lead]
    return len(basis)


def verify_host(rows):
    """Test deterministic reductions against a direct quartic expansion."""
    owners = defaultdict(list)
    for i, row in enumerate(rows):
        for e in row:
            owners[e].append(i)
    direct = defaultdict(int)
    columns = {}
    for j in range(len(rows)):
        for i in range(j):
            col = 1 << (j*(j-1)//2+i)
            columns[i, j] = columns[j, i] = col
            for e in rows[i]:
                for f in rows[j]:
                    if e & f == 0:
                        direct[e|f] ^= col

    def wedge(e, f):
        v = 0
        for i in owners[e]:
            for j in owners[f]:
                v ^= columns.get((i, j), 0)
        return v

    active = defaultdict(list)
    for e, f in combinations(owners, 2):
        if e & f == 0:
            if len(owners[e]) > len(owners[f]):
                e, f = f, e
            active[e|f].append((e, f))

    pp, pm, mm, more, same_owner = {}, {}, [], [], []
    # D_PP, D_PM, E_PM, E_MM, E_mix, in the order of the proof.
    eliminated = [0]*5
    for t, pairs in active.items():
        v = 0
        for e, f in pairs:
            v ^= wedge(e, f)
        require(direct[t] == v)
        if len(pairs) > 1:
            more.append((pairs, v))
            continue
        e, f = pairs[0]
        if len(owners[e]) > 1:
            mm.append((e, f, v))
        else:
            i = owners[e][0]
            if owners[f] == [i]:
                require(v == 0)
                same_owner.append(v)
                continue
            key = tuple(sorted((i, owners[f][0]))) if len(owners[f]) == 1 else (i, f)
            group = int(len(owners[f]) != 1)
            table = (pp, pm)[group]
            if key in table:
                require(table[key] == v)
                eliminated[group] += 1
            else:
                table[key] = v

    # Flags refer to the original single-partition equations. A removed
    # PM representative is still available through its PP expansion.
    def pp_span(i, f):
        return 2 <= len(owners[f]) <= 3 and all(
            tuple(sorted((i, j))) in pp for j in owners[f])

    def pm_span(e, f):
        return 2 <= len(owners[e]) <= 3 and all((i, f) in pm for i in owners[e])

    def covered(e, f):
        if len(owners[f]) == 1:
            return tuple(sorted((owners[e][0], owners[f][0]))) in pp
        if len(owners[e]) == 1:
            i = owners[e][0]
            return (i, f) in pm or pp_span(i, f)
        return pm_span(e, f) or pm_span(f, e)

    keep = list(pp.values()) + same_owner
    for (i, f), v in pm.items():
        if pp_span(i, f):
            eliminated[2] += 1
        else:
            keep.append(v)
    for e, f, v in mm:
        if covered(e, f):
            eliminated[3] += 1
        else:
            keep.append(v)
    for pairs, v in more:
        if all(covered(e, f) for e, f in pairs):
            eliminated[4] += 1
        else:
            keep.append(v)
    require(len(keep) + sum(eliminated) == len(active))
    require(all(t in active for t in direct))
    require(binary_rank(keep) == binary_rank(direct.values()))
    return eliminated


def host_checks():
    """Exhaust full matching multisets, then test larger sampled hosts."""

    def matchings(nodes):
        if not nodes:
            yield ()
            return
        for i in range(1, len(nodes)):
            e = (1 << nodes[0]) | (1 << nodes[i])
            for rest in matchings(nodes[1:i]+nodes[i+1:]):
                yield (e,)+rest

    # A fixed sample supplements the two exhaustive multiset counts.
    rng = Random(20261213)
    for b in (3, 4):
        total = [0]*5
        exhaustive = 0
        for rows in combinations_with_replacement(matchings(tuple(range(2*b))), 6-b):
            total = [v+w for v, w in zip(total, verify_host(rows))]
            exhaustive += 1
        sampled = 0
        for n in (10, 12, 16, 20):
            for m in (n*n//16, n*n//8, n*n//5, 28*n*n//100):
                for _ in range(6):
                    rows = []
                    for _ in range(m):
                        x = rng.sample(range(n), 2*b)
                        rows.append(tuple((1 << x[2*i]) | (1 << x[2*i+1]) for i in range(b)))
                    total = [v+w for v, w in zip(total, verify_host(rows))]
                    sampled += 1
        require(exhaustive == (680 if b == 3 else 5565))
        require(sampled == 96 and all(total))
        print(f"b={b}, exhaustive={exhaustive}, seeded samples={sampled}, "
              "quartic rank preserved across all five deletion classes.")


def block_masks(n, k):
    return [sum(1 << x for x in indices) for indices in combinations(range(n), k)]


def partition_queries():
    # A and B have overlap h. C is disjoint from A and B.
    tested = 0
    for d in range(2, 7):
        a = (1 << d) - 1
        c = a << (2*d)
        for h in range(d):
            b = ((1 << h) - 1) | (((1 << (d-h)) - 1) << d)
            outside = (b & ~a) & -(b & ~a)
            parts = [q for q in block_masks(3*d, d) if not q & ~(b | c)]
            # For each cross partition orient towards the fixed outside bit.
            chosen = [q for q in parts if q & outside and q != b]
            require(len(chosen) == comb(2*d, d)//2 - 1)
            require(all(q & c and q & ~a & b for q in chosen))
            require(len(set([c] + chosen)) == len(chosen)+1)
            both = [q for q in parts if q not in (b, c)]
            require(all(0 < (q & c).bit_count() < d for q in both))
            require(len(set(both + [c])) == comb(2*d, d) - 1)
            tested += 1
    print(f"Orientation: {tested} initial degree/overlap pairs, D = 2 through 6.")
    # Noninitial queries. The two chosen blocks meet the transversal in
    # their distinct markers. Every overlap from zero through d-1 occurs.
    pairs = 0
    for d in range(2, 7):
        a = (1 << d)-1
        b = a << (2*d)
        for overlap in range(d):
            other = (((1 << overlap)-1) |
                     (((1 << (d-overlap))-1) << d))
            seen = set()
            for c, marker in ((a, 1 << (d-1)), (other, 1 << d)):
                require(c & marker)
                pool = [1 << i for i in range(3*d) if (b | c) >> i & 1]
                queries = {sum(u) for u in combinations(pool, d) if marker in u}
                require(c in queries and len(queries) == comb(2*d, d)//2)
                require(not queries & seen)
                require(all(q == c or (q & b and q & c) for q in queries))
                seen |= queries
            pairs += 1
    print(f"Orientation: {pairs} pairs of marked blocks, D = 2 through 6.")


def response_tables():
    # One direct response or two responses on complementary blocks.
    count = 0
    for g, b in ((3, 3), (3, 4), (10, 2)):
        width = 2*g - 1
        slots = width*(b-1)
        weights = [2**k * 3**(slots-k) for k in range(slots+1)]
        total = 0
        mask = sum(1 << (2*i+1) for i in range(g-1))
        for pattern in range(1 << slots):
            count += 1
            q = pattern
            for _ in range(b-1):
                if not (q & 1 or q & (q >> 1) & mask):
                    break
                q >>= width
            else:
                total += weights[pattern.bit_count()]
        require(F(total, 5**slots) == response(F(2, 5), g, b))
    print(f"Response alternatives: {count} binary assignments at p = 2/5.")


def restrictions():
    # Enumerate all graphs on six slots with transversal number at least four.
    # This includes overlapping choices and cases without an all-private edge.
    edges = block_masks(6, 2)
    triples = block_masks(6, 3)
    eligible = 0
    count = no_private_edge = 0
    profiles = []
    for pin in range(64):
        for shared in range(64):
            if pin & shared or 2*pin.bit_count() + shared.bit_count() > 4:
                continue
            private = 63 ^ pin ^ shared
            for excluded in [0] + [1 << i for i in range(6) if shared >> i & 1]:
                profiles.append((pin, shared, private, excluded))
    for mask in range(1 << len(edges)):
        graph = [e for i, e in enumerate(edges) if mask >> i & 1]
        if not all(any(e & t == e for e in graph) for t in triples):
            continue
        eligible += 1
        for e in graph:
            require(sum(1 for f in graph if not e & f) >= 2)
        for pin, shared, private, excluded in profiles:
            count += 1
            live = [e for e in graph if not e & (pin | excluded)]
            require(any(e & private for e in live))
            no_private_edge += not any(e & private == e for e in live)
    require(no_private_edge > 0)
    print(f"Local rank: {eligible} graphs, {count} restrictions including "
          f"{no_private_edge} without a fully private surviving edge.")


def disjoint_residuals():
    # Up to relabeling, list the number of shared positions in each live
    # block. Other shared slots lie in the row outside these live blocks.
    # D outside positions represent the possible outside vertices of B.
    profiles = choices = isolations = 0
    for d in range(2, 6):
        for p in range(d):
            quota = 2*d-2*p
            k = min(d, d+1-p)
            for live in range(d+1-p, d+2):
                for shared in combinations_with_replacement(range(d+1), live):
                    for extra in range(quota-sum(shared)+1):
                        profiles += 1
                        blocks = [((1 << d)-1) << (j*d) for j in range(live)]
                        shared_bits = sum(((1 << a)-1) << (j*d)
                                          for j, a in enumerate(shared))
                        shared_bits |= ((1 << extra)-1) << (d*live)
                        outside = ((1 << d)-1) << (d*live+extra)
                        pool = [1 << i for i in range((d*live)+extra+d)
                                if (shared_bits | outside) >> i & 1]
                        for candidate in combinations(pool, d):
                            choices += 1
                            b = sum(candidate)
                            if (b & shared_bits).bit_count() >= k:
                                continue
                            # This coefficient of f_i g_i has one possible
                            # contributor, even allowing the diagonal term.
                            a = next((v for v in blocks
                                      if v & ~shared_bits and not v & b), 0)
                            require(a != 0)
                            y = a | b
                            require(y.bit_count() == 2*d)
                            sources = [v for v in blocks if v & y == v
                                       and not (y ^ v) & ~(outside | shared_bits)]
                            require(sources == [a])
                            require(all((u | v) != y for u, v in combinations(blocks, 2)))
                            isolations += 1
    print(f"Disjoint top terms: {profiles} profiles, {choices} candidate blocks, "
          f"{isolations} forced zero coefficients.")


def bilinear_bias():
    # Compute the sign sum from all x, y. Count distinct row combinations
    # independently to determine rank. Include singular and zero tables.
    dot_sums = [sum((-1)**((u & y).bit_count()) for y in range(16))
                for u in range(16)]
    counts = [0]*5
    for rows in product(range(16), repeat=4):
        values = span(rows)
        rank = len(set(values)).bit_length()-1
        counts[rank] += 1
        require(sum(dot_sums[v] for v in values) * 2**rank == 256)
    require(counts == [1, 225, 7350, 37800, 20160])
    for rank in range(5):
        require(sum(counts[:rank+1]) <= 2**(8*rank))
    print(f"Bilinear bias: {sum(counts)} matrices, counts by rank {counts}.")


def differences():
    # Evaluate repeated additive differences directly in Z/4.
    checked = 0
    for k in range(2, 6):
        size = 1 << k
        for coefficient in range(4):
            # Include every codimension-one monomial with prescribed coefficients.
            values = [coefficient * (x == size-1) +
                      sum((i+1) * (x | (1 << i) == size-1) for i in range(k))
                      for x in range(size)]
            for flips in range(1 << (k+1)):
                axes = [0] + list(range(k))
                table = values
                for bit, axis in enumerate(axes):
                    shift = ((flips >> bit) & 1) << axis
                    table = [(table[x ^ shift]-table[x]) % 4 for x in range(size)]
                expected = 2*(coefficient % 2) if flips == (1 << (k+1))-1 else 0
                require(table == [expected]*size)
                checked += size
    print(f"Repeated differences: {checked} coefficients, flips and base points.")


def span(rows):
    words = [0]
    for row in rows:
        words += [x ^ row for x in words]
    return words


def bases(n):
    for k in range(n+1):
        for pivot in combinations(range(n), k):
            choices = [(i, j) for j in range(n) if j not in pivot
                       for i, p in enumerate(pivot) if p < j]
            for flags in product((0, 1), repeat=len(choices)):
                rows = [1 << p for p in pivot]
                for (i, j), flag in zip(choices, flags):
                    rows[i] |= flag << j
                yield rows


def projections():
    # At every stage use a basis of the remaining projection. The final
    # outside restriction must be recoverable from any one selected basis.
    n = 6
    spaces = drops = checks = 0
    for basis in bases(n):
        spaces += 1
        words = span(basis)
        used = []
        free = (1 << n)-1
        for _ in range(4):
            chosen = 0
            rank = 0
            for i in range(n):
                b = 1 << i
                if b & free:
                    values = {w & (chosen | b) for w in words}
                    if len(values) > 1 << rank:
                        chosen |= b
                        rank += 1
            require(1 << rank == len({v & free for v in words}))
            if used and 0 < rank < used[-1].bit_count():
                drops += 1
            used.append(chosen)
            free ^= chosen
            for previous in used:
                # Linear differences suffice for every affine translate.
                require(all(w & previous or not w & free for w in words))
                checks += 1
    require(spaces == 2825 and drops > 0)
    print(f"Greedy projections: {spaces} spaces, {checks} implications, "
          f"{drops} strict positive rank drops.")


if __name__ == "__main__":
    print("Rational certificates for three and four products")
    recursion_certificates()
    quartic_certificates()
    host_checks()
    print("Baseline certificates and local checks")
    baseline_certificates()
    partition_queries()
    response_tables()
    restrictions()
    disjoint_residuals()
    bilinear_bias()
    differences()
    projections()
