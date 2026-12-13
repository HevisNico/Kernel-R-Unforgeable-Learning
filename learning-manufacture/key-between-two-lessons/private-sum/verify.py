"""Reproducible profile tests. The proof covers all real parameter values."""
from itertools import product
from native import (calibrate, n, gate, outer, receiver, public_stage, decode,
                    deficit, TOL, mp, moment, profile, require, DEFAULT)

SIGNS = (-1, 1)
EDGES = ((n(".14"), n(".30")), (n(".57"), n(".64")))


def show(x):
    return mp.nstr(x, 12)


def precise():
    ports = [outer(*v) for v in product(SIGNS, repeat=5)]
    u = [moment(p) for p in ports]
    dates = []
    error = [n(0)]*2
    checks = 0
    for p,q in product(ports, repeat=2):
        a,b = calibrate(p,q)
        dates.append(a+b)
        f,w = receiver(p,q,a[0],b[1])
        g,z = receiver(p,q,a[1],b[0])
        # Integrate at 3, soon after recovery, before a long idle could
        # obscure a disagreement in the last significant digits.
        y = deficit(w,n(3))
        v = deficit(z,n(3))
        error[0] = max(error[0],abs(f-1),abs(g-1))
        error[1] = max(error[1],abs(y-v))
        checks += 1
    require(max(error) < TOL, "exact schedule replay")
    print("CALIBRATED MODE")
    print("Ordered receiver corner pairs =",checks)
    print("Largest protected moment ratio =",show(max(u)/min(u)))
    print("Largest FIRE error and forward reserve difference =",*(show(t) for t in error))
    for k in range(4):
        col = [t[k] for t in dates]
        print(("A0","A1","B0","B1")[k],"range",show(min(col)),show(max(col)))


def windows():
    rows = {k: [] for k in range(3)}
    cases = 0
    for ga,gb in product(SIGNS, repeat=2):
        p,q = outer(ga),outer(gb)
        arrivals = []
        for i,j in product((0,1), repeat=2):
            for x,y in product(EDGES[i],EDGES[j]):
                f,_ = receiver(p,q,x,y)
                arrivals.append((i+j,f))
        for parts in product(SIGNS, repeat=3):
            G = gate(*parts)
            for clocks in product(*[tuple(map(n, dates)) for dates in
                                   ((".005",".015"),(".666",".672"),(".445",".455"),("2.895","2.905"))]):
                split = set()
                for c,f in arrivals:
                    out, _ = public_stage(G,f,clocks)
                    require(decode(out) == c, "public decoding")
                    if c == 1:
                        split.add(out)
                    rows[c].append((f,)+out)
                    cases += 1
                require(len(split) == 1, "full split waveform")
    print("WINDOW MODE")
    print("Joint clock, gain, cap, bit and arrival endpoint cases =",cases)
    for c,values in rows.items():
        print("Sum",c,"observed date ranges for internal, public 1, public 2")
        print("   ",*[(show(min(col)),show(max(col))) for col in zip(*values)])
    print("PASS  All sums recovered and all mixed public profiles identical at fixed pilots and device")


def controls():
    p,q = outer(-1,-1,1,-1,-1),outer(1,1,-1,1,1)
    G = gate()
    exact = calibrate(p,q)
    ordinary = (n(".22"),n(".61"))
    print("FOUR INPUTS ON AN ASYMMETRIC DEVICE")
    print("Calibrated dates A0,A1,B0,B1 =",*(show(v) for v in exact[0]+exact[1]))
    for i,j in product((0,1), repeat=2):
        f,w = receiver(p,q,exact[0][i],exact[1][j])
        out,z = public_stage(G,f)
        print(i,j,show(f),*(show(v) for v in out),"decoded",decode(out))
        require(i+j == decode(out), "example")
    print("SEPARATING CONTROLS")
    f,w = receiver(p,q,*ordinary)
    g,z = receiver(p,q,*reversed(ordinary))
    u,wu = public_stage(G,f)
    v,wv = public_stage(G,g)
    require(f != g and u == v, "private timing leak removed at public output")
    print("Uncalibrated internal dates =",show(f),show(g))
    print("Public dates for both orientations =",*(show(k) for k in u))
    for label,first,second,t in (("receiver",w,z,"3"),("gate",wu,wv,"5.2")):
        gap = abs(deficit(first,n(t))-deficit(second,n(t)))
        require(gap > TOL, "internal reserve distinguishes in coarse mode")
        print("Exact",label,"reserve gap at",t,"=",show(gap))
    # Even total receiver work, without a port label, can identify the first arrival.
    require(profile(p) != profile(q), "work witness")
    print("Receiver work jumps at first input =",show(profile(p)),show(profile(q)))
    # Put an arrival on the wrong side of the guard deliberately.
    x,_ = public_stage(G,n(".80"))
    y,_ = public_stage(G,n("1.16"))
    require(decode(x) == 0 and decode(y) == 2, "lost timing guard")
    # Independent pilots are essential to a clean public output.
    drift = list(DEFAULT)
    drift[2] += n(".001")
    altered,_ = public_stage(G,f,tuple(drift))
    require(decode(altered) == 1 and altered != u, "correlated pilot control")
    print("Orientation-dependent pilot shift changes output time by",show(altered[0]-u[0]))
    print("PASS  All negative controls separated their intended views")


if __name__ == "__main__":
    windows()
    controls()
    precise()
