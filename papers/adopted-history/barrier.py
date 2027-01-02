"""A rigorous interval for the Bernoulli self-training barrier, epsilon=1/6.

Python 3.10+ standard library. Run python3 -I -B barrier.py.
All shortest-path work, including comparisons, uses integers. Decimal.ln is
correctly rounded; its neighbouring decimals bracket each natural logarithm.
"""
from collections import deque
from decimal import Decimal, localcontext, ROUND_HALF_EVEN
from functools import lru_cache

DIGITS = 20
SCALE = 10**DIGITS


@lru_cache(maxsize=None)
def logs(k):
    """Integer bounds on SCALE * log(k). Exponent shifts are exact here."""
    assert k >= 1
    v = Decimal(k).ln()
    lo = v.next_minus().scaleb(DIGITS)
    hi = v.next_plus().scaleb(DIGITS)
    # int truncates towards zero. All inputs to int are nonnegative.
    return (0, 0) if k == 1 else (int(lo), int(hi)+1)


def coefficients(n):
    # x_i=(8n+i)/(12n), q=5/6. Let A_i=8n+i, C_i=4n-i and D=10n.
    # D KL(x_j/q || S(x_i)) = H_j + T_i + A_j U_i, with
    # H_j=A_j log A_j + (D-A_j) log(D-A_j) - D log D,
    # T_i=D log(A_i^2+C_i^2) - 2D log C_i,
    # U_i=2(log C_i - log A_i).
    # All components below are multiplied by SCALE, rounding outwards.
    D = 10*n
    hd = logs(D)
    terms = [[], []]
    for i in range(n+1):
        a, c = 8*n+i, 4*n-i
        la, lc, ld, ls = logs(a), logs(c), logs(D-a), logs(a*a+c*c)
        for k in (0, 1):  # lower, upper
            h = a*la[k]+(D-a)*ld[k]-D*hd[1-k]
            t = D*(ls[k]-2*lc[1-k])
            u = 2*(lc[k]-la[1-k])
            terms[k].append((a, h, t, u))
    logs.cache_clear()
    return terms


def shortest(terms, boxes, verify=False):
    """Nodes are points i (upper) or boxes [x_i,x_{i+1}] (lower).

    From node i to a lower j, use x_i as source and x_{j+boxes} as
    destination. Minimize over all j<i with an exact lower envelope.
    """
    top = len(terms)-1-boxes
    dist = [0]*(top+1)
    pred = [-1]*(top+1)
    hull = deque()
    for i in range(top+1):
        if i:
            _, _, t, u = terms[i]
            assert u < terms[i-1][3]
            # Query arguments decrease. A losing line of smaller slope
            # can never recover against the next line.
            while len(hull) >= 2:
                m, b, _ = hull[0]
                r, s, _ = hull[1]
                if m*u+b < r*u+s:
                    break
                hull.popleft()
            m, b, pred[i] = hull[0]
            dist[i] = t+m*u+b
            if verify:
                assert dist[i] == min(
                    dist[j]+terms[j+boxes][1]+t+terms[j+boxes][0]*u
                    for j in range(i))
        if i == top:
            break
        m, h, _, _ = terms[i+boxes]
        b = dist[i]+h
        # Slopes increase. For lines (l,a),(r,s),(m,b), the middle
        # one is dispensable if (a-s)/(r-l) <= (s-b)/(m-r).
        while len(hull) >= 2:
            l, a, _ = hull[-2]
            r, s, _ = hull[-1]
            assert l < r < m
            if (a-s)*(m-r) > (s-b)*(r-l):
                break
            hull.pop()
        hull.append((m,b,i))

    path = [top]
    total = 0
    while path[-1]:
        i = path[-1]
        j = pred[i]
        assert 0 <= j < i
        a, h, _, _ = terms[j+boxes]
        _, _, t, u = terms[i]
        total += h+t+a*u
        path.append(j)
    assert total == dist[top]
    return total, path


def enclosure(n, verify=False):
    low, high = coefficients(n)
    left, _ = shortest(low, 1, verify)
    right, path = shortest(high, 0, verify)
    assert 0 < left <= right
    return left, right, 10*n*SCALE, path


def endpoint(num, den, digits, up):
    """Floor or ceil a positive rational at the requested decimal place."""
    scale = 10**digits
    w = (num*scale + (den-1 if up else 0))//den
    return f"{w//scale}.{w%scale:0{digits}d}"


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    print("epsilon = 1/6, q = 5/6, a = 2/3, b = 3/4; natural logarithms")
    print("N        V lower         V upper          1/V lower      1/V upper")
    for n in (256, 2048, 8192, 32768):
        lo, hi, unit, path = enclosure(n, verify=(n==256))
        print(f"{n:5}   {endpoint(lo,unit,12,False)}  {endpoint(hi,unit,12,True)}"
              f"   {endpoint(unit,hi,8,False)}   {endpoint(unit,lo,8,True)}")
    assert 1000*(hi-lo) < lo
    print(f"Final integer certificate: {lo} <= {unit} V <= {hi}")
    print(f"Upper path: {len(path)-1} steps; x_i=(8N+i)/(12N), N={n}")
    for start in range(0, len(path), 12):
        print(" ".join(map(str,path[start:start+12])))


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 32
        ctx.rounding = ROUND_HALF_EVEN
        main()
