"""Finite energy, observer and source controls, standard library only."""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict, Counter
from math import exp, expm1
from cells import load, table, slot, block_view, release, need, PHASES, a, gain, sensor


def rational_bounds():
    # The interval obligations on the underlying slot come from PR 64.
    # This proves the extra scalar bounds for the switched energy law.
    q = Q
    sensor_max = q(".975")*(2+q(".021")/2)
    protected = q(".75")+q("1.1")*q(".834")
    ready = lambda dt: q(".9")+q(".45")*q(dt)
    tx = sensor_max+protected+ready(".452")
    rx = 2*sensor_max+protected+ready(".905")
    gate = 4*sensor_max+2*protected+ready(".452")+ready(".629")
    need(sensor_max<q("1.961") and protected<q("1.668"), "cycle bounds")
    need(tx<q("4.8") and rx<7 and gate<14, "per-slot budgets")
    need(q(".75")+q(".451")+q(".01")>q("1.14") and
         q(".75")+q(".452")+q(".03")<q("1.30"), "early delivery")
    need(q("1.14")+q(".451")+q(".01")>q("1.57") and
         q("1.14")+q(".452")+q(".03")<q("1.64"), "late delivery")
    need(99-2*gate > 71, "finite reserve lower bound")
    # exp(10)>sum of the first five terms, enough for both refills.
    lb = sum(q(10**k,den) for k,den in enumerate([1,1,2,6,24]))
    need(lb > 330 and q(30*11,1)/lb<1, "idle recharge for either architecture")
    print("PASS  Rational per-slot upper bounds, transmitters <4.8, receiver <7, gate <14")
    print("PASS  Pump pause over two slots stays above 71 and recharges above 99")


def profile_checks():
    count = 0
    worst = 0.
    for device in product((-1,1), repeat=7):
        for delay in product((.01,.03),repeat=2):
            for clocks in product((.005,.015),(.666,.672),(1.445,1.455),(3.895,3.905)):
                u = slot((0,1),device,delay,clocks)
                v = slot((1,0),device,delay,clocks)
                need(block_view(u,v)==block_view(v,u), "public traces")
                left,right = release(u,v),release(v,u)
                gap = max(abs(x-y) for x,y in zip(left,right))
                worst=max(worst,gap)
                need(gap<1e-12 and max(left+right)<29, "deficits")
                for b in [(0,0),(1,1)]:
                    slot(b,device,delay,clocks)
                count+=1
    print("PASS ",count,"device and timing fixtures, all four input pairs per fixture")
    print("Largest forward deficit rounding difference =",format(worst,".4g"))


def finite_law():
    rows=table()
    # Joint pair distribution with positive correlation and unequal marginals.
    weights={(0,0):6,(0,1):5,(1,0):2,(1,1):3}
    seen=defaultdict(Counter)
    for s,t in product(PHASES,repeat=2):
        view = block_view(rows[s],rows[t])
        keep = s!=t and sum(s)==sum(t)==1
        if keep:
            need(s[0]==1-s[1],"agreement")
        seen[view,keep][s[0] if keep else -1] += weights[s]*weights[t]
    accepted=[d for (_,keep),d in seen.items() if keep]
    need(len(accepted)==1 and accepted[0]==Counter({0:10,1:10}),"balanced source")
    need(sum(sum(d.values()) for d in seen.values())==256, "total mass")
    print("PASS  Correlated biased joint law (6,5,2,3)/16 gives masses 10/256 and 10/256")
    # Conditional fairness of a word is stronger than per-bit fairness.
    words=Counter((k,)*8 for k in (0,1))
    need(len(words)==2, "correlation witness")
    print("CONTROL  Repeating one fair bit eight times gives only two words")
    odds=(9*9,1*1)
    print("CONTROL  Reversing the source odds within a block gives guess probability",
          Q(max(odds),sum(odds)))


def controls():
    t = table()
    u,v = t[0,1],t[1,0]
    print("EXAMPLE  Mixed receiver dates",format(u.internal,'.12f'),format(v.internal,'.12f'))
    print("EXAMPLE  Public dates",*(format(x,'.12f') for x in u.public))
    print("EXAMPLE  Receiver costs",format(u.costs[2],'.12f'),format(v.costs[2],'.12f'))
    need(abs(u.costs[2]-v.costs[2])>.005,"one-slot counterexample")
    print("CONTROL  Single-slot refill start difference",format(10*abs(u.costs[2]-v.costs[2]),'.12f'))
    print("PASS  Paired receiver cost",format(u.costs[2]+v.costs[2],'.12f'),"in either order")
    for coupling in (0.,1e-8,1e-5,1e-3):
        gap = abs(release(u,v,coupling=coupling)[0]-release(v,u,coupling=coupling)[0])
        k = 10*coupling
        analytic = -expm1(-12*k)*expm1(.39*k)*load(u.parts[0], k)
        need(abs(gap-analytic)<1e-13, "translated transmitter profile")
        need((analytic>0)==(coupling>0), "coupling boundary")
        print("Coupling",format(coupling,".3g"),"TX A refill deficit gap",format(gap,".9g"))
    # Time-dependent drift, same sign in slot two in both hypothetical histories.
    vz=slot((1,0),perturb=(.003,0.))
    uz=slot((0,1),perturb=(.003,0.))
    gap=abs(block_view(u,vz)[2][2]-block_view(v,uz)[2][2])
    need(gap>1e-6 and u.public==v.public==vz.public==uz.public,"drift witness")
    print("CONTROL  Second-slot drift of 0.003 leaves receiver debt gap",format(gap,".9g"))
    # Internal work remains a local witness.
    j=[a*(sensor(i,-i,i,i).M+gain(i,.3*exp(1.2))) for i in (-1,1)]
    need(j[0]!=j[1],"internal work is not hidden")
    print("CONTROL  Live receiver work jumps",*(format(x,'.9f') for x in j))


if __name__=="__main__":
    rational_bounds()
    finite_law()
    controls()
    profile_checks()
