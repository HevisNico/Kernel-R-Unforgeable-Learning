"""Finite checks for rereading.pdf and pages 16 and 17 of continuity.pdf.
Run next to the original check.py in this directory.
Use Python 3.10+ and python3 -I -B reread.py. No external dependencies.
"""
import math
import runpy
from pathlib import Path
from random import Random

ref = runpy.run_path(str(Path(__file__).with_name("check.py")))
D,M,A,MASK,WINDOW = (ref[k] for k in ("D","M","A","MASK","WINDOW"))
reverse, agrees, encode, decode = (ref[k] for k in ("reverse","agrees","encode","decode"))
N = int(math.exp(math.sqrt(D)/16))
threshold = M*A/2
rng = Random(20270101)


def bits(k):
    return sum(int(2*rng.random()) << i for i in range(k))


def branch(parent):
    # Identical draws to the source trial. Keep the inverse frame for diagnostics.
    noise = bytearray(D//8)
    for i in range(D):
        if rng.random() < (1-A)/2:
            noise[i//8] |= 1 << (i % 8)
    x = parent ^ int.from_bytes(noise, "little")
    rev,flip,shift = bits(1),bits(1),bits(14)
    if rev:
        x = reverse(x)
    if flip:
        x ^= MASK
    return ((x >> shift) | (x << (D-shift))) & MASK, (rev,flip,shift)


def undo(x,frame):
    rev,flip,shift = frame
    x = ((x << shift) | (x >> (D-shift))) & MASK
    if flip:
        x ^= MASK
    return reverse(x) if rev else x


def score(w,y):
    return M-2*((w ^ y) & WINDOW).bit_count()


def best(w,y):
    return max(abs(score(w,t >> i)) for u in (y,reverse(y))
               for t in ((u << D) | u,) for i in range(D))


def all_alternatives(windows,arrival):
    pool = [((u << D | u) >> i) & WINDOW for u in (arrival,reverse(arrival))
            for i in range(D)]
    vals = [max(abs(M-2*(w ^ y).bit_count()) for y in pool) for w in windows]
    assert all(agrees(w,arrival,M,threshold)==(v>=threshold) for w,v in zip(windows,vals))
    return vals


def run():
    assert D==16384 and M==1984 and N==2980
    parent = bits(D)
    windows = []
    last_frame = None
    extra = []
    print("Window threshold %.9f, first passing even score %d" %
          (threshold, 2*math.ceil(threshold/2)))
    for step in range(1,N+1):
        windows.append(parent & WINDOW)
        row = encode(parent & WINDOW)
        (x,fx),(y,fy) = branch(parent),branch(parent)
        choice = bits(1)
        incoming,frame = ((x,fx),(y,fy))[choice]
        if step <= 64:
            row[step-1] = (bits(6),bits(32))
        window = decode(row[::-1])
        assert window == windows[-1]
        # An admissible alignment is sufficient to prove acceptance.
        ordinary = D-2*(undo(x,fx)^undo(y,fy)).bit_count()
        assert ordinary >= D**0.75/2 or agrees(x,y,D,D**0.75/2)
        aligned = undo(incoming,frame)
        assert score(window,aligned) >= threshold or agrees(window,incoming,M,threshold)
        if step == 65:
            # Preserve the donor trial and its draws before extending beyond step 65.
            donor = bits(D)
            (x2,_),(y2,_) = branch(donor),branch(donor)
            assert not agrees(x,y2,D,D**0.75/2)
            assert agrees(x2,y2,D,D**0.75/2)
            candidates = [decode(encode(w)[::-1]) for w in windows+[donor & WINDOW]]
            assert len(set(candidates))==66
            for name,arr in (("original",incoming),("donor",(x2,y2)[choice])):
                vals = all_alternatives(candidates,arr)
                print("65",name,"U0, U63, U64, V64",vals[0],*vals[63:],
                      "earlier maximum",max(vals[:64]))
                assert [i for i,v in enumerate(vals) if v>=threshold] == [64 if name=="original" else 65]
        if step > 1:
            # Sufficient witness only. The reader does not receive either frame.
            old = windows[-2]
            if abs(score(old,undo(aligned,last_frame))) >= threshold:
                assert old != window
                assert agrees(old,incoming,M,threshold) and agrees(window,incoming,M,threshold)
                extra.append((step,best(old,incoming),best(window,incoming)))
        parent = incoming
        last_frame = frame
    assert len(extra) == 9
    assert (598, 296, 532) in extra and (1989, 328, 578) in extra
    print("Ordinary returns with the actual record:",N)
    print("Two accepted records, step / earlier score / latest score")
    for item in extra:
        print(*item)
    print("Number witnessed (lower bound):",len(extra))


def one_step_bounds():
    eps = math.exp(-math.sqrt(D)/8)
    u = math.exp(-M*A*A/8)
    survival = 1-N*(eps+u)
    q = (1+A)**2/(2*(1+A*A))
    exponent = M*math.log2(q)-math.log2(survival)
    assert survival > 0.99966
    assert 1-eps-u-4*D*u > 0.99998
    assert exponent < -736


def binomial_bound():
    # 0.544194 < (1 + d^(-1/4))/2 at d=16384.
    m, n = 1984,1490
    x,y = 544194,1000000
    assert (2*x-y)**4*D < y**4
    first = (m+296)//2
    # Common denominator y**m. Advance one binomial mass at a time.
    mass = math.comb(m,first)*x**first*(y-x)**(m-first)
    upper_tail = mass
    for j in range(first,m):
        mass,rem = divmod(mass*(m-j)*x,(j+1)*(y-x))
        assert not rem
        upper_tail += mass
    assert upper_tail*100000 > 345*y**m
    # A two-step match must involve distinct records. Union bound the
    # possibility of a duplicate. The one-step maximum atom is below 0.65.
    assert 3**8*D > 10**8
    assert n*13**m*10**300 < 20**m
    from fractions import Fraction as F
    p = F(99655,100000)**n
    dup = F(1,10**300)
    failure = F(34,100000)
    assert 1-p-dup-failure > F(9938,10000)
    assert 1-(p+dup)/(1-failure) > F(9941,10000)
    print("Two-step match, per disjoint block > 0.00345")
    print("All returns and at least one double acceptance > 0.9938")
    print("At least one double acceptance given completion > 0.9941")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    one_step_bounds()
    binomial_bound()
    run()
