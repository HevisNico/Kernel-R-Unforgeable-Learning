"""One exact-score reader demonstrated numerically at 90 decimal digits.

NumPy computes the calibrated frozen affine rows in binary64. Decimal then
iterates the soft transfer model with these constants. Only the winning name,
one ordinary probability, and the calibration enter the reader. No correction
or age is sent. The infinite-depth argument is separate from this example.

Usage: python3 -B ladder.py PATH_TO_CHECKPOINT [PATH_TO_MODULES]
"""
from decimal import Decimal as D, localcontext
from pathlib import Path
import sys

DEPTH = 8
ZERO, ONE, TWO = D(0), D(1), D(2)
V = 512


def rows(H, W, group, soft):
    K = H[:4] @ H[group].T / 128
    A = H[:4] @ W.T - K @ soft(H[group] @ W.T)
    return [[D(float(v)) for v in x] for x in A], [[D(float(v)) for v in x] for x in K]


def transfer(calibration, targets):
    A, K = calibration
    columns = list(zip(*targets, strict=True))
    out = []
    for base, coeffs in zip(A, K, strict=True):
        k, l, m, n = coeffs
        odds = [(TWO*(v+k*x+l*y+m*r+n*s)).exp()
                for v,(x,y,r,s) in zip(base, columns, strict=True)]
        total = sum(odds)
        out.append([p/total for p in odds])
    return out


def score(P,z):
    # Ordinary probability on the first transfer prefix.
    row = P[0]
    return row[z].sqrt()/sum(p.sqrt() for p in row)


def reference(R,z,mass):
    v = [((ONE-mass)/(V-1))]*V
    v[z] = mass
    return transfer(R,[v]*4)


def reader_thresholds(R,z):
    # Supply thresholds on demand. None of the true trajectories enter here.
    state = [reference(R,z,D("0.82")), reference(R,z,D("0.9999"))]
    while True:
        yield score(state[0],z),score(state[1],z)
        state = [transfer(R,P) for P in state]


def read(observed, references):
    for age,(first,second) in enumerate(references):
        if observed < first:
            return age,False
        if observed < second:
            return age,True
    raise ArithmeticError("Insufficient reference coverage or precision")


def generate(E,R,names,z,f):
    # Three source votes and one true report, followed by one correction.
    initial = [ZERO]*V
    for v in names:
        initial[v] = D("0.3")
    initial[z] += D("0.3")
    initial[f] += D("0.1")
    P = transfer(E,[initial]*4)
    mixed = [[D("0.8")*p for p in row] for row in P]
    for row in mixed:
        row[f] += D("0.2")
    P = transfer(R,mixed)
    for _ in range(DEPTH+1):
        assert all(row[z]>D("0.999") for row in P)
        yield score(P,z)
        P = transfer(R,P)


def experiment(path):
    from checkpoint import Model, RELAY, SOURCE, NAMES, soft
    import numpy as np
    model = Model(path)
    H = np.array([model.forward([model.encode(s)])[1][0] for s in RELAY+SOURCE])
    E = rows(H,model.emb,slice(-4,None),soft)
    R = rows(H,model.emb,slice(4),soft)
    print("Ordinary probability on the first relay. 90-digit iteration.")
    print("Winner  silent fits   probability difference   reading gap")
    total = 0
    for z in NAMES:
        # Cache the references once per winner. DEPTH is only the test range.
        stream = reader_thresholds(R,z)
        refs = [next(stream) for i in range(DEPTH+1)]
        observations = {f:list(generate(E,R,NAMES,z,f)) for f in NAMES}
        w = next(v for v in NAMES if v!=z)
        for n in range(DEPTH+1):
            d,c = observations[w][n], observations[z][n]
            r,s = refs[n]
            previous = refs[n-1][1] if n else ZERO
            assert previous<d<r<c<s
            for f in NAMES:
                assert read(observations[f][n],refs)==(n,f==z)
                total += 1
            if n in [0,1,2,4,8]:
                gap = min(d-previous,r-d,c-r,s-c)
                print(f"{z:6}  {n:11}   {c-d:.3E}   {gap:.3E}")
    print("Correct joint reads of age and agreement",total,"of",4*(DEPTH+1))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    default = Path(__file__).resolve().parent.parent
    sys.path.insert(0,str(Path(sys.argv[2]) if len(sys.argv)>2 else default))
    with localcontext() as ctx:
        ctx.prec = 90
        experiment(sys.argv[1])
