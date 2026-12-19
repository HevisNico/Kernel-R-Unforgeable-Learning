"""Exact checks for the delayed cut and the six-fifths criterion.

Run python3 -I -S delayed.py.  Only --generate needs NumPy and SciPy.
This reuses the linear forms and the directed rounding in the first note.
"""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import json
import runpy
import sys

HERE = Path(__file__).resolve().parent
FILE = HERE / "delayed.json"
old = runpy.run_path(str(HERE / "certificate.py"))
# Scaled by K. The earlier coordinate a now denotes contact size s.
one, X, r, e, f, i, j, w, g, s, H = (
    old[k] for k in "one X r e f i j w g a z".split()
)
Y = H-X
T = H-Q(2,3)
rho = Q(".8809")
cap, contact, span = (rho*Q(t) for t in (".20", ".03", ".225"))
eta = Q(".000001")
pad = Q(".07")
angles = [(9,100), (13,100), (1,5), (2,5)]
slopes = old["slopes"](angles)
ends = old["ENDS"] + [(Q(0), Q(0))]
cosines = ends[:-1] + [(Q(".46"), Q(1)), (Q(".53"), Q("1.323")),
                        (Q(".6036"), Q("1.75"))]
middle = [(Q(".283"), Q(0), Q(".5")),
          (Q(".2525"), Q(".053"), Q(".553")),
          (Q(".2692"), Q(".053"), Q(".606"))]


def tests(length, outside, bound=None):
    # Each affine expression is required to be nonnegative at a failure.
    rows = [r+eta-b*(rho-length)+k*outside for b,k in cosines]
    if bound is not None:
        rows.extend(r+eta-u*(rho-bound)+v*outside for u,v in slopes)
    return rows


def joint(length, outside, high, read):
    return [r+eta-b*(rho-length)+k*outside-b2*high+k2*read
            for b,k in slopes for b2,k2 in slopes]


def combined(I, J, W, G, C, S):
    m = rho-H+W+G
    adjacent = 2*m-(rho-I-J-C)
    return [r+eta-Q(1,2)*m-delta*adjacent-gamma*C
            -bx*I+kx*W-by*(J-S)+ky*(G-S)
            for bx,kx in ends for by,ky in ends for gamma,delta,cost in middle
            if bx+by+cost <= 1]


def inside(key, rows, side, length, single=False, hit_only=False):
    if side == 'terminal':
        yield key, rows
        return
    I,J,W,G,V = (j,i,g,w,X) if side == 'A' else (i,j,w,g,Y)
    C = length-I-s
    full = length+J-s
    d = V-length-G+s
    more = rows+[G-s,C,d]+tests(full,d)+combined(I,J,W,G,C,s)
    if single:
        more += [W+G-s-T]
    if not hit_only:
        yield key+'.zero', more+[-s]
    yield key+'.hit', more+joint(full,d,I,W)+tests(full,d,full)


def systems():
    common = [T,Y,Q(1,3)-r,i-w,j-g,X-j-w,Y-i-g,
              2*r-rho+H-w-g,w+g-T]+combined(i,j,w,g,0*one,0*one)

    def edge(bound):
        return tests(i+j,X-j-w,bound)+tests(i+j,Y-i-g,bound)

    # First family. B has a contributing internal run. The two
    # delay cases precede a split of the original both-large case.
    for internal in (0,1):
        U, V = f+internal*r, e+r
        both = common+[e-i,f-j,e+f-r-T,X-U,Y-V]
        if not internal:
            both.append(j-f)
        both += tests(U,X-U,U if internal else None)+tests(V,Y-V,V)
        for large in (0,1):
            bound = i+j if large else r
            base = both+[(1 if large else -1)*(i+j-r)]+edge(bound)
            if not large:
                base += tests(r,X-j-w-pad*(r-i-j),r)
            guard = [w-T,e-r,s-contact,V-i-span,cap-T]
            for label,grid in [
                ('wait',guard+[T-w]),
                ('limit',guard+[T-cap+eta]),
                ('small',[w-T,g-T,e-r,contact-s]),
                ('low',[w-T,g-T,e-r,span-r]),
                ('past',[w-T,g-T,e-r,T-cap+eta]),
                ('below',[w-T,g-T,r-e])]:
                if not internal and label == 'below':
                    grid += [T-w]
                if not internal and label in ('wait','below'):
                    grid += [e-i+j-r]
                key = f'both.{internal}.{large}.{label}'
                hit = label not in ('small','below')
                yield from inside(key,base+grid,'B',V,hit_only=hit)

    # Second family. At least one end is long.
    base = common+[i-r,i+g-r-T]+edge(i+j)
    base += tests(j,X-j)+tests(i,Y-i,i)+tests(i+j-r,X-j-T+g)
    base += joint(i+j,X-j-w,j,g)
    extra = {'B':[Y-i-r]+tests(i+r,Y-i-r,i+r),
             'A':[X-j-r]+tests(j+r,X-j-r,j+r),
             'terminal':[H-1]}
    for side,condition in extra.items():
        length = (j if side=='A' else i)+r
        short = base+condition+[r-j,w-T]
        bins = [Q(t,8) for t in (0,1,2,3,4,6,8)]
        for index,(lo,hi) in enumerate(zip(bins,bins[1:])):
            rows = short+[i-r-lo*i,hi*i-i+r,
                          g+i-r-lo*(i-w)-T+eta,g+hi*w-T+eta]
            key = f'short.{side}.{index}'
            if side == 'B':
                yield from inside(key+'.low',rows+[span-r],side,length,True,True)
                yield from inside(key+'.past',rows+[T-cap+eta],side,length,True,True)
                rows += [contact-s]
            yield from inside(key,rows,side,length,True)
        if side!='A':
            long = base+condition+[j-r,j+w-r-T]
            long += tests(j,X-j,j)+tests(i+j-r,Y-i-T+w)
            yield from inside('long.'+side,long,side,length,True)


def constants():
    # The ordered approximation uses the same alpha. A margin absorbs
    # every fixed polynomial in the exact specialization.
    if not rho < Q(1,3)/Q('.37839') < Q(37,42):
        raise ArithmeticError('rounding margin')
    if (rho-Q(2,3))/2 <= Q('.107') or cap >= Q(1,3):
        raise ArithmeticError('scan parameters')
    x,y = old['slopes']([(7,100)])[0]
    if (x-y*pad)*(rho-Q(1,3)) <= Q(1,3)+eta:
        raise ArithmeticError('padding density')
    # The two core bounds for the six-fifths result meet at
    # |L|+|P| = 2*k*t/b. The loss is worst at t = n/32.
    b,k = Q('.1765'),Q('.24')
    penalty = k/2-(k-b)*k/b
    margin = b-3*k/5-(1+penalty)/32
    if not k/2 < b < k or penalty <= 0 or margin != Q(7,35300):
        raise ArithmeticError('short runs')
    print('Six-fifths precision margin 7/35300 of n')


def transfer():
    trig = runpy.run_path(str(HERE / 'cosine.py'))
    trig['verify_pi']()
    _,hi = trig['coefficients']()
    for c,b,k in [('.29731','.6036','1.75'),('.84675','.1765','.24')]:
        trig['end_test'](hi,Q(c),Q(b),Q(k))
    unit = trig['UNIT']
    clip,loss = Q('.6571'),Q('.606')
    if (1/clip)**loss.denominator > 2**loss.numerator:
        raise ArithmeticError('middle deletion')
    floor = (unit*clip).__ceil__()
    coeff = [Q(max(x,floor)**3,unit**2).__ceil__() for x in hi]
    trig['certify'](coeff,3*Q('.2692'),'middle floor 6571/10000, power 3')


def verify():
    generate = sys.argv[1:] == ['--generate']
    if sys.argv[1:] and not generate:
        raise SystemExit('usage: delayed.py [--generate]')
    data = {} if generate else json.loads(FILE.read_text())
    seen, counts, terms = set(), Counter(), 0
    for name,rows in systems():
        if name in seen:
            raise ArithmeticError('repeated case')
        if generate:
            data[name] = old['discover'](rows)
        terms += old['check'](rows,data[name])
        counts[name.split('.')[0]] += 1
        seen.add(name)
    if seen != set(data) or tuple(counts[k] for k in ('both','short','long')) != (32,42,3):
        raise ArithmeticError('incomplete coverage')
    if generate:
        FILE.write_text(json.dumps(data,sort_keys=True).replace(']], "',']],\n"')+'\n')
    print('Delayed cut',dict(counts))
    print(len(seen),'systems and',terms,'positive integer multipliers')


if __name__ == '__main__':
    constants()
    transfer()
    verify()
    print('PASS using exact rational arithmetic')
