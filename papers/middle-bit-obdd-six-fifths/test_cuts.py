"""Independent finite tests for the reduction to the cut lemma. Python 3.10+."""
from random import Random


def low(k):
    return (1 << k) - 1


def first(word, n):
    return (word & -word).bit_length() - 1 if word else n


def reverse(word, n):
    return int(format(word, f"0{n}b")[::-1], 2)


def crossing(U, V, n):
    g = n // 5
    u, w = first(U, n), n - V.bit_length()
    q = 4*g - U.bit_count() - V.bit_count()
    d, c = min(w, 2*g), min(u, 2*g)
    left = d - (U >> (n-d)).bit_count()
    right = c - (V & low(c)).bit_count()
    return min(left, right) - q, left > right


def check(U, V, n):
    delta, swap = crossing(U, V, n)
    assert delta == 0
    if swap:
        U, V = reverse(V, n), reverse(U, n)
    g = n // 5
    a, b = U.bit_count(), V.bit_count()
    q = 4*g - a - b
    u, w = first(U, n), n - V.bit_length()
    d = min(w, 2*g)
    end, R = n-w, n-d
    F = u - (V & low(u)).bit_count()
    assert q == d - (U >> R).bit_count() and q <= F
    if u >= end:
        p = 2*g
        assert q <= g
        if max(a, b) < p:
            assert (V & low(n-p)).bit_count() + ((U >> g) & low(p)).bit_count() >= p
        Hx = low(R) & ~U
        Hy = low(n) & ~V
        for shift in range(p+1):
            Hx &= ~(V >> shift)
            Hy &= ~(U << shift)
        assert not Hx & low(end) and not Hy >> u
        if w <= p:
            assert Hx == 0 and Hy.bit_count() <= p
        elif u >= R:
            assert R - end + Hy.bit_count() <= p
        else:
            assert 2*Hx.bit_count() - (u-end) + Hy.bit_count() <= p
        return "separated"
    cap = w > 2*g
    t0 = min(max(a,b), 2*g if cap else n//2)
    assert t0 >= g
    xmask, ymask = low(R) & ~U, low(n) & ~V
    found = None
    for p in range((2 if cap else 4)*g+1):
        xmask &= ~(V >> p)
        ymask &= ~(U << p)
        if p < t0:
            continue
        assert xmask >> (n-p) == 0
        xx, yy = xmask & low(end), ymask & ~low(u)
        i = j = 0
        if xx:
            k = first(xx, n)
            r = (V & low(k)).bit_length()
            v = k + first(V >> k, n)
            i = v-p-r
            assert xx == ((low(v-p) ^ low(r)) & ~U) and v <= end
        if yy:
            k = first(yy, n)
            l = (U & low(k)).bit_length()
            t = k + first(U >> k, n-k)
            j = t-l-p
            assert yy == ((low(t) ^ low(l+p)) & ~V) and l >= u
        s, h = xmask.bit_count(), ymask.bit_count()
        assert h == F+yy.bit_count()
        if min(h+2*s, h+i+w-d, s+u+j) > p:
            found = (p, bool(xx), bool(yy), v if xx else None, n-l if yy else None)
    if found is None:
        return "single"
    p, ix, iy, v0, v1 = found
    assert p < (2 if cap else 4)*g
    case = ("C" if cap else "R") + ("x" if ix else "-") + ("y" if iy else "-")
    tests = {"R--": "PU", "Rx-": "UTE", "R-y": "UE", "Rxy": "PXE",
             "C--": "PU", "Cx-": "P", "C-y": "PE", "Cxy": "P"}[case]
    for X,Y,L,Q in [(U,V,v0,q), (reverse(V,n),reverse(U,n),v1,F)]:
        u0, w0 = first(X,n), n-Y.bit_length()
        if "T" in tests:
            # Twice the linearly interpolated tail at p/2.
            if (X >> (p//2)).bit_count() + (X >> ((p+1)//2)).bit_count() >= 2*p:
                return case + "/T"
        for name, r in [("P",p), ("U",u0)]:
            if name not in tests:
                continue
            if 2*r < p:
                continue
            lo, hi = max(r,2*p-r), min(n,r+p)
            B = ((Y >> lo) & low(max(0,hi-lo))).bit_count()
            if (X >> r).bit_count()+B >= p:
                return case + "/H"
        if L is None:
            continue
        B = (Y >> L).bit_count()
        A = (X & low(L)).bit_count()
        if "X" in tests and L+B >= 2*p and 1000*(A+B-p) >= g and A+2*B+u0 >= 2*p:
            return case + "/L"
        A = (X >> p).bit_count()
        assert Q <= w0 - (X >> (n-w0)).bit_count()
        S = A+B
        if "E" in tests and S >= p and 1000*(S+L+Q-n) >= g and (A+Q >= p or S+Q+p >= n-w0):
            return case + "/E"
    raise AssertionError((n,U,V,case,p))


def main():
    rng = Random(50126)
    runs = {}
    def record(U,V,n):
        label = check(U,V,n)
        runs[label] = runs.get(label,0)+1
    n = 10
    for U in range(1<<n):
        for V in range(1<<n):
            if crossing(U,V,n)[0] == 0:
                record(U,V,n)
    print("All crossing pairs for n=10", sum(runs.values()))
    for n in (30, 80, 200):
        for _ in range(1000):
            block = rng.randrange(1, n//2+1)
            chunks = [list(range(start,min(start+block,n))) for start in range(0,n,block)]
            order = [(side,chunk[::rng.choice((-1,1))]) for side in range(2) for chunk in chunks]
            rng.shuffle(order)
            U = V = low(n)
            for side, chunk in order:
                for k in chunk:
                    if side:
                        V ^= 1<<k
                    else:
                        U ^= 1<<k
                    if crossing(U,V,n)[0] == 0:
                        record(U,V,n)
                        break
                else:
                    continue
                break
            else:
                raise AssertionError("no crossing")
    print("Including 3000 block orders", runs)
    # Force the less common tests with concrete interval configurations.
    for scale in [1, 2, 5, 10]:
        def interval(i, j):
            return low(j*scale) ^ low(i*scale)
        for args, label in [((interval(3,10), interval(11,18), 20*scale), "Rxy/L"),
                            ((interval(62,124), interval(62,98), 200*scale), "Rx-/E")]:
            assert check(*args) == label, (args, check(*args))
    print("Eight scaled interval checks passed.")


if __name__ == "__main__":
    main()

