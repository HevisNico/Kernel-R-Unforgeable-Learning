"""Checks for 'Is the past the side that holds?'

Python 3.10+ and the standard library. Finite probability checks use fractions. The final limit diagnostic uses floats.
No random draws, repository files or network calls are used.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import cosh, log, sinh


def channel_slope(q, p):
    return (q*p-1)/(q-1)


def accuracy(q, p):
    return max(p, (1-p)/(q-1))


def exclusion(q, p):
    return 1-min(p, (1-p)/(q-1))


def comparison_grid():
    counts = Counter()
    for q in range(3,10):
        for i,j,k in product(range(13),repeat=3):
            if i <= j:
                continue
            total = i+j+(q-2)*k
            a,b,c = (F(w,total) for w in (i,j,k))
            x,y = (channel_slope(q,p) for p in (a,b))
            lo = -F(1,q-1)
            forward = bool(x and lo <= y/x <= 1)
            reverse = bool(y and lo <= x/y <= 1)
            assert forward == (c <= b)
            assert reverse == (c >= a)
            counts['selected' if forward else 'other' if reverse else 'neither'] += 1
            if b<c<a:
                assert accuracy(q,a)-accuracy(q,b)==(q-2)*(a-c)/(q-1)>0
                assert exclusion(q,b)-exclusion(q,a)==(q-2)*(c-b)/(q-1)>0
            for high,low in ((x,y),(y,x)):
                if high and lo <= low/high <= 1:
                    # Check a full row of the simulated channel via symmetry.
                    p = (1+(q-1)*high)/q
                    r = (1+(q-1)*low/high)/q
                    assert p*r+(1-p)*(1-r)/(q-1)==(1+(q-1)*low)/q
            assert (a-c)**2-(b-c)**2 == (a-b)*(1-q*c)
    assert all(accuracy(2,F(j,10))==accuracy(2,1-F(j,10)) for j in range(11))
    print("Alphabet sizes 3 to 9, channel comparisons:",sum(counts.values()))
    print("Selected dominates %d, other %d, neither %d" %
          (counts['selected'],counts['other'],counts['neither']))


def column_test():
    # n=2 and exp(beta/n)=3. A reference score sum +1 means m=1/2.
    # Condition on absolute column sums, NEVER on the scored probe.
    base = F(3)
    words = list(product((-1,0,1),repeat=2))

    def p(i,v):
        b = base**i
        return b**sum(v)/(b+1+1/b)**2

    checked = 0
    for mags in product(range(3),repeat=3):
        mass = {1:F(1)}
        last = 1
        rho = F(1)
        for h in mags:
            nxt = defaultdict(F)
            for i,w in mass.items():
                for v in words:
                    if abs(sum(v))==h:
                        nxt[sum(v)] += w*p(i,v)
            mass = nxt
            e = base**(2*last*h)
            rho *= (e-1)/(e+1)
            last = h
        probe = defaultdict(F)
        for i,w in mass.items():
            for v in words:
                probe[v[0]] += w*p(i,v)
        z = sum(probe.values())
        a,b,c = (probe[j]/z for j in (1,-1,0))
        v = base**last
        norm = v+1+1/v
        assert (a+b,a-b,c)==((v+1/v)/norm,rho*(v-1/v)/norm,1/norm)
        if last and rho:
            assert (b>=c)==(rho<=(v-1)/(v+1))
        else:
            assert a==b
        checked += 1
    print("Masked next-column tests:",checked)
    a,b,c = (sum(p(1,v) for v in words if v[0]==j) for j in (1,-1,0))
    assert (a,b,c)==(F(9,13), F(1,13), F(3,13))
    print("Nearest exact guesses:",accuracy(3,a),accuracy(3,b))
    print("Nearest exclusions:",exclusion(3,a),exclusion(3,b))
    x,y = a,b
    for d in range(7):
        x1,y1 = accuracy(3,x),accuracy(3,y)
        assert x1-y1==(F(3,13) if d%2==0 else -F(1,13))/2**d
        print(f"Distance {d}: {x1}  {y1}  gap {x1-y1}")
        x,y = (1-x)/2,(1-y)/2
    return a-c,b-c


def statistic(joint, func):
    # Squared reduction for estimating func(target) from the reading.
    marg = defaultdict(F)
    weighted = defaultdict(F)
    for (reading,target),p in joint.items():
        marg[reading] += p
        weighted[reading] += p*func[target]
    return sum(weighted[y]**2/v for y,v in marg.items() if v)-sum(weighted.values())**2


def check_history(name, paths, alpha, gamma, depth, reversible):
    # Entries path[0], path[1] are the two near contents. Subsequent
    # indices wrap for a periodic process, negative indices go backwards.
    mu = defaultdict(F)
    for path,p in paths.items():
        mu[path[0]] += p
    assert sum(mu.values())==1
    contrasts = []
    residuals = []
    for d in range(depth+1):
        left,right,near,far = (defaultdict(F) for _ in range(4))
        for path,p in paths.items():
            x,y = path[0],path[1]
            near[x,path[d]] += p
            far[x,path[d+1]] += p
            for z,m in mu.items():
                weight = alpha*(z==x)+gamma*(z==y)+(1-alpha-gamma)*m
                assert weight>=0
                left[z,path[-d]] += p*weight
                right[z,path[1+d]] += p*weight
        total = F()
        ref = F()
        for value,m in mu.items():
            func = {j:F(j==value) for j in mu}
            advantage = statistic(left,func)-statistic(right,func)
            expect = (alpha**2-gamma**2)*(statistic(near,func)-statistic(far,func))
            if reversible:
                assert advantage==expect
            total += advantage/m
            ref += expect/m
        assert total==ref
        contrasts.append(total)
        residuals.append(len(mu)-1-sum(
            statistic(far,{j:F(j==s) for j in mu})/m for s,m in mu.items()))
        assert residuals[-1]>=0
        assert sum(contrasts)==(alpha**2-gamma**2)*residuals[-1]
    weights = [F(1,j+1) for j in range(depth+1)]+[F()]
    assert sum(a*b for a,b in zip(contrasts,weights)) == (alpha**2-gamma**2)*sum(
        x*(w-v) for x,w,v in zip(residuals,weights,weights[1:]))
    print(name, "summed feature advantages:", ' '.join(map(str,contrasts)))
    return contrasts


def cyclic(seq):
    rotations = Counter(seq[i:]+seq[:i] for i in range(len(seq)))
    return {path: F(count,len(seq)) for path,count in rotations.items()}


def content(alpha,gamma):
    # Nine consecutive ternary anchors, stored in the order 0,...,4,-4,...,-1.
    paths = {}
    for init in range(3):
        for increments in product((1,2),repeat=8):
            line = [init]
            for step in increments:
                line.append((line[-1]+step)%3)
            paths[tuple(line[4:]+line[:4])] = F(1,3*2**8)
    d = check_history("Original ternary", paths, alpha,gamma,3,True)
    assert d==[2*F(32,169)*F(3,4)*F(1,4)**j for j in range(4)]
    # Equal weight on all cyclic shifts. 0011 is reversible, 000112 is not.
    d = check_history("Period four",cyclic((0,0,1,1)),F(3,5),F(1,5),2,True)
    assert d==[F(8,25),-F(8,25),F(8,25)]
    seq = (0,0,0,1,1,2)
    assert seq[::-1] not in cyclic(seq)
    check_history("Asymmetric cycle",cyclic(seq),F(3,5),F(1,5),4,False)
    same = {(i,)*5:F(1,3) for i in range(3)}
    assert not any(check_history("Constant",same,F(3,5),F(1,5),2,True))


def roots():
    # Scores are external to the independent symbol innovations.
    # Conditional on every score word, any mark can be sampled first.
    checked = 0
    for scores in product((-1,0,1),repeat=3):
        distributions = [Counter() for _ in range(7)]
        for ds in product((1,2),repeat=3):
            offsets = [0]
            for s,d in zip(scores,ds):
                x = offsets[-1]
                e = {1:0,-1:d,0:-d}[s]
                offsets.extend([(x+e)%3,(x+d)%3])
            def generate(root, seed, replace=None):
                raw = [None]*len(offsets)
                raw[root] = seed if root or replace is None else replace
                for i,x in enumerate(offsets):
                    if i != root:
                        raw[i] = (raw[root]+x-offsets[root])%3
                if replace is not None:
                    raw[0] = replace
                return tuple(raw)
            for root in range(7):
                for seed in range(3):
                    rec = generate(root,seed)
                    distributions[root][rec] += 1
                    # Replace the leftmost anchor by the third value.
                    new = 3-rec[0]-rec[2]
                    assert new not in (rec[0],rec[2])
                    after = generate(root,seed,new)
                    assert after[0]!=after[2]
                    assert (after[1]!=rec[1])==(root==0)
                    checked += 1
        assert all(d==distributions[0] for d in distributions)
    print("Seven possible roots, equal record laws, replacements checked:",checked)



def preference():
    # Rational values of exp(u) at a known sign (rho=1).
    for i in range(1,101):
        x = F(100+i,100)
        z = x+1+1/x
        a,b,c = x/z,1/(x*z),1/z
        s = a-b
        k = (a-c)**2-(b-c)**2
        assert a*b==c*c and s>0
        assert 2-k/s>0 and (2-k/s)**2==4-3*s*s
        assert k==s**3/(1+c)
        assert (a*a-b*b)/s==1-c
    print("Exact preference identities:",i)


def onset():
    # If u is the field on the positive branch, beta=u/g(u).
    # beta - 3/2 is small so this final diagnostic uses moderate fields.
    print("Positive branch (floating point diagnostic)")
    print("field     beta     native / delta^1.5    extra / delta^0.5")
    for x in (log(3), .4, .2, .1, .05, .025):
        z = 1+2*cosh(x)
        m = 2*sinh(x)/z
        beta = x/m
        delta = beta-1.5
        raw = m*(1-3/z)
        tag = m*(1-1/z)
        if x==log(3):
            assert abs(m-8/13)<1e-14 and abs(raw-32/169)<1e-14
            assert abs(tag-80/169)<1e-14
        print(f"{x:.5f}   {beta:.7f}      {raw/delta**1.5:.7f}            {tag/delta**.5:.7f}")
    assert abs(raw/delta**1.5-16/9)<.001 and abs(tag/delta**.5-8/9)<.001


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    comparison_grid()
    A,B = column_test()
    content(A,B)
    roots()
    preference()
    onset()

