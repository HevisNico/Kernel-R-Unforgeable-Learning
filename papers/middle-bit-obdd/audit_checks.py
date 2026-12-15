"""Finite checks for the middle-bit OBDD lower bound in main.pdf.

Python 3.10+, standard library only. Run with python3 audit_checks.py.
No files or inputs required. Assertions remain active with python -O.
Large parameter checks use exact integer inequalities.
"""

from itertools import combinations
from fractions import Fraction


def check(ok, *info):
    if not ok:
        raise AssertionError(info)


def mask_table(n, t):
    """Mark windows on the OTHER factor, in original, unreflected positions."""
    windows = [sum(1 << r for r in range(n) if n-1-t <= i+r <= n-1)
               for i in range(n)]
    marks = [0] * (1 << n)
    for s in range(1, 1 << n):
        i = s.bit_length()-1
        marks[s] = marks[s ^ (1 << i)] | windows[i]
    return marks


def avoiding_order(n, slack):
    """Can some permutation avoid all cuts satisfying Lemma 2?

    All choices of n unread positions are possible initially. Only propagate
    a state to its children if the current cut is unusable. We explicitly
    try every choice of next bit at all such states.
    """
    full = (1 << n)-1
    marks = [mask_table(n, t) for t in range(n//2+1)]
    frontier = (sum(1 << i for i in c) for c in combinations(range(2*n), n))
    visited = 0
    for j in range(n+1):
        next_states = set()
        for state in frontier:
            visited += 1
            u, v = state & full, state >> n
            t = min(n//2, max(u.bit_count(), v.bit_count()))
            hx = n-(u | marks[t][v]).bit_count()
            hy = n-(v | marks[t][u]).bit_count()
            if 3*t >= n and min(hx, hy) <= j+slack and max(hx, hy) <= t:
                continue
            if state == 0:
                return True, visited
            bits = state
            while bits:
                bit = bits & -bits
                next_states.add(state ^ bit)
                bits -= bit
        if not next_states:
            return False, visited
        frontier = next_states
    raise RuntimeError("unreachable")


def cube(mask):
    return [s for s in range(mask+1) if not s & ~mask]


def moments(n):
    """Check the exact second moment and its upper bound.

    Directly count visits to each residue by all (u,r) with 0<=r<w,
    and separately compute the two terms in the identity of Lemma 3.
    """
    N = 1 << n
    total = 0
    for D in range(N):
        pts = cube(D)
        M = len(pts)
        for e in (0, 1):
            ys = range(1 << e, N, 2 << e)
            a = (D & ((1 << (n-e))-1)).bit_count()
            for k in range(1, n+1):
                w = 1 << (n-k)
                b = (D & ((1 << max(n-k-e,0))-1)).bit_count()
                acc = 0
                for y in ys:
                    freq = [0]*N
                    for u in pts:
                        for r in range(w):
                            freq[(u*y+r) % N] += 1
                    acc += sum((N*c - M*w)**2 for c in freq)
                observed = Fraction(acc, len(ys)*N*(M*w)**2)
                exact = Fraction(1 << k,1 << a)-Fraction(1,1 << b)
                check(observed == exact <= Fraction(1 << (k+e), M),
                      "moment", n, D, e, k, observed, exact)
                total += 1
    return total


def target_tests(n):
    """Test Lemma 4 against the worst permitted q(Y), independently of smoothing.

    A row lists for every translation q whether there is no hit. A subcube
    sum over A becomes additions of cyclic shifts. Pack one count per byte.
    In this test n <= 8 and |C(B)| <= 64 for nonvacuous bounds, so there is
    no carry. The recurrence takes O(1) big-integer operations per subcube.
    """
    N = 1 << n
    check(n <= 8)
    points = [cube(mask) for mask in range(N)]
    tested = informative = choices = 0
    worst_ratio_squared = Fraction(0)
    example = None
    for D in range(N):
        U = points[D]
        candidates = sorted(points[(N-1)^D])
        for e in (0,1):
            ys = range(1 << e, N, 2 << e)
            for k in range(1,n+1):
                tested += len(candidates)
                p = 1 << (k+e)
                # The squared RHS equals p*(|C(B)|+p)/(|C(D)|*|C(B)|).
                eligible = [b for b in candidates if
                            p*(len(points[b])+p) < len(U)*len(points[b])]
                if not eligible:
                    continue
                check(max(len(points[b]) for b in eligible) < 256)
                informative += len(eligible)
                length = 2 << (n-k)
                misses = {b:0 for b in eligible}
                for y in ys:
                    # For a=0, mark [ -u*y, -u*y+length ) as a hit.
                    full_mask = (1 << N)-1
                    small_mask = (1 << length)-1
                    hit = 0
                    for u in U:
                        hit |= small_mask << ((-y*u) % N)
                    holes = full_mask & ~(hit | (hit >> N))
                    if not holes:  # every q already hits for every a
                        continue
                    packed = int.from_bytes(bytes((holes>>i)&1 for i in range(N)),
                                            "little")
                    sums = {0:packed}
                    for b in candidates[1:]:
                        lo = b & -b
                        parent = sums[b-lo]
                        shift = 8*((y*lo) % N)
                        rotated = (parent >> shift) | ((parent & ((1<<shift)-1))
                                                       << (8*N-shift))
                        sums[b] = parent+rotated
                    for b in eligible:
                        # Maximize over all N translations for this particular y.
                        misses[b] += max(sums[b].to_bytes(N,"little"))
                choices += N*len(ys)*len(eligible)
                for b in eligible:
                    m = len(points[b])
                    rhs2 = Fraction(p*(m+p),len(U)*m)
                    risk2 = Fraction(misses[b],len(ys)*m)**2
                    check(risk2 <= rhs2, "target", n,D,b,e,k,risk2,rhs2)
                    if risk2 > worst_ratio_squared*rhs2:
                        worst_ratio_squared = risk2/rhs2
                        example = (D,b,e,k,misses[b],len(ys)*m)
    check(tested == (3**n)*2*n, n, "disjoint mask count")
    return informative,choices,worst_ratio_squared,example


def flip_and_hidden(n):
    """Count sign-switch intervals, orientation ambiguity, hidden collisions."""
    N = 1 << n
    half = N//2
    distance = lambda x: min(x % N, (-x) % N)
    vals = []
    for s in range(N):
        switches = [(i >= half) != ((i+s) % N >= half) for i in range(N)]
        count = sum(switches)
        check(count == 2*distance(s), n,s,"flip fraction")
        check(sum(sw and not switches[i-1] for i,sw in enumerate(switches)) <= 2,
              n,s,"number of intervals")
        vals.append(count)
    for s in range(N):
        for sp in range(N):
            if (s >= half) == (sp >= half):
                check(2*distance(s-sp) == abs(vals[s]-vals[sp]), n,s,sp,"label")
    for d in range(1,N):
        counts = [0]*(half+1)
        for q in range(1,N,2):
            counts[distance(q*d)] += 1
        count = 0
        for radius,c in enumerate(counts):
            count += c
            # Probability <= 4*radius/N, the estimate with radius 4w.
            check(count*N <= 4*radius*half, n,d,radius,"odd multiplier")


def forbidden_shift():
    """Counterexample if the shift in Lemma 4 may depend on A as well as Y.

    n=24, k=9, e=0. Free mask 15211 << 9. Divide the circle by 2^9.
    A gap > 128 between consecutive images leaves 128 consecutive empty
    points. The permitted q cannot in general cancel Y*A to exploit this.
    """
    from itertools import pairwise
    small = 1 << 15
    U = cube(15211)
    check(len(U) == 1024)
    bad = 0
    for y in range(1, small, 2):
        pts = sorted((y*u) % small for u in U) + [small]
        if any(b-a > 128 for a,b in pairwise(pts)):
            bad += 1
    risk = Fraction(bad, small//2)
    check(risk == Fraction(6113,8192) and risk**2 > Fraction(33,64))
    print("Miss probability with the forbidden shift, at least",risk)


def reflection():
    """Check the parameters and algebra of the label-free counterexample.

    This supplementary example tests what can happen without the label
    hypothesis in Lemma 6. We construct both witnesses for all 4096 prescriptions of the 12 bits in
    T, separately for both reflected inputs.
    """
    B = 560
    t, n = 6*B, 12*B
    H, N = 1 << t, 1 << n
    ks = (8,12,16,120,4,20)
    h = 1 + sum(1 << (j*B-k) for j,k in enumerate(ks,1))
    w = H << 128
    y = (pow(h,-1,N)*(1-N//4)) % N
    lo = [1,1+2*h]
    mult = [y,N-y]
    check(0 < lo[1] < H and (h*y) % N == 1+3*N//4)
    check((lo[1]*mult[1]+lo[0]*mult[0]) % N == N//2-2)
    check(y % 4 == 1 and h % 4 == 1)
    check((H*y % N < N//2) != (H*(N-y) % N < N//2))
    E = 1 << (5*B)
    r = h % (2*E) - E//16
    check(0 <= r < 1 << (4*B-119))
    check(Fraction(17,H) + Fraction(16*r,E) < Fraction(1,1 << 670))
    check(Fraction(1 + (1 << (4*B+1)),H) < Fraction(1,1 << 670))
    check(len({i for k in ks for i in range(k-4,k)}) == 24)
    witnesses = 0
    for a,Y,sign in zip(lo,mult,(1,-1)):
        high0 = a*Y//H
        for start in [0,H-(1 << 129)]:
            c = (sign*h*(start-high0)) % H
            chunks = []
            for j,k in enumerate(ks,1):
                scale = 1 << (j*B)
                # Round to nearest sixteenth of a turn, using exact integers.
                row = []
                for digit in range(4):
                    desired = (2*digit+1)*(scale//8)
                    nibble = ((sign*(desired-c)*16 + scale//2)//scale) % 16
                    row.append(nibble << (k-4))
                chunks.append(row)
            for pattern in range(1 << 12):
                u = sum(row[pattern >> (2*i) & 3] for i,row in enumerate(chunks))
                check(u < 1 << 120)
                z = (c+sign*h*u) % H
                seen = sum(((z >> (j*B-2)) & 3) << (2*j-2) for j in range(1,7))
                check(seen == pattern, "pattern",pattern)
                P = [(v+H*z)*vY % N for v,vY in zip(lo,mult)]
                check(P[0]//(N//2) == P[1]//(N//2))
                check(P[0 if sign==1 else 1]//H == start+u)
                if start == 0:
                    check(min((P[0]-P[1])%N, (P[1]-P[0])%N) > 4*w)
                witnesses += 1
    print("Threshold witnesses in the example with different labels",witnesses)


def constant_checks():
    """Sufficient uniform estimates for n>=2048. See Section 7 for monotonicity."""
    n = 2048
    t = (n+2)//3
    check(16*n*32 < 1 << (n//60))
    check(12 < 1 << (t-128))
    check(Fraction(1,1 << 103)*(1+Fraction(1,1 << 127)) < Fraction(1,1 << 100))
    check(2**(n//9-1) >= 2**((n+9)//10))
    check(Fraction(49*13*4,1 << (n//45)) + Fraction(49*2,1 << 26)
          < Fraction(1,16))
    check(Fraction((1 << 135)**48 * (1 << 134) * (1 << 24),1) == 1 << 6638)
    check(4+(16 << 129) < 1 << 135 and 1+(16 << 128) < 1 << 134)
    # Dropping the +1 in Lemma 2 really does lose some orders.
    for odd in range(3,10,2):
        check(avoiding_order(odd,0)[0], odd, "expected stronger claim to fail")
    print("Uniform constants and strengthened cut counterexamples passed.")


def main():
    constant_checks()
    forbidden_shift()
    reflection()
    states = 0
    for n in range(2,13):
        found,visited = avoiding_order(n,1)
        check(not found, n,"permutation avoids all valid cuts")
        states += visited
        print(f"n={n:2d}  checked all orders via {visited:,} states",flush=True)
    print(f"Total reachable states {states:,}",flush=True)
    print("Exact variance identities",sum(moments(n) for n in range(2,8)),flush=True)
    num = choices = 0
    for n in range(2,9):
        informative, trials, worst, example = target_tests(n)
        num += informative
        choices += trials
        print("Small targets",n,informative,trials,worst,example,flush=True)
    print("Total nonvacuous parameter sets and multiplier/shift pairs",num,choices)
    for n in range(2,11):
        flip_and_hidden(n)
    print("Flip counts, orientation and odd multiplier tests passed through n=10.")


if __name__ == "__main__":
    main()
