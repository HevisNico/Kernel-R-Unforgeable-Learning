"""Exact interval and transcript counts for a two-range supply monitor.

The component and observation intervals below are assumptions, not fits.
"""
from fractions import Fraction as Q
from math import comb, factorial
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

micro=Q(1,10**6)
milli=Q(1,1000)
S=Q("3.3")
dev=milli
ESR=Q(".1")
Ta,Tr=40,80
RA=(9900,10100)
RR=(Q("9.9"),Q("10.1"))
C=(1,Q("1.2"))
L=(Q(".0015"),Q(".003"))
off=50*micro
qa,qr=micro,2*milli
ea,er=Q(".05")*micro,Q(".1")*milli
initial=(Q("3.295"),Q("3.305"))
lo=Q("3.1749")
capA,capR=13,7


def operation():
    # Up to first exit from the claimed box. U is ideal capacitor voltage.
    low_i=(S-dev-initial[1])/RA[0]
    high_i=(S+dev-lo+ESR*L[1])/RA[0]
    assert high_i<L[0]
    assert initial[0]-Ta*(L[1]-low_i)/C[0]>lo
    wmin=lo-ESR*(L[1]-low_i)
    assert wmin>Q("3.1745")
    assert high_i+ea<capA*qa and low_i-ea>-Q(".75")*qa
    # Fixed feed resistance and ESR. Any later apparent decrease is bounded.
    wiggle=(2*dev+ESR*(L[1]-L[0]))/RA[0]+2*ea
    assert wiggle<qa/2
    # Four parallel branch feeds each reach a local rail. Additional work
    # allowed from the board node, including controller and capacitor leakage.
    lower=4*(Q("3.1745")-Q("1.85"))/3030
    upper=4*(initial[1]-Q("1.75"))/2970+Q(".0009")
    assert L[0]<lower<upper<L[1]
    assert 81920*Q(".00044")<Ta
    print("Acquisition   U lower bound (V)",float(lo),"board voltage above 3.1745 V")
    print("  Observed current enclosure (uA)",f"{float((low_i-ea)/micro):.6f}",
          f"{float((high_i+ea)/micro):.6f}")
    print("  Largest backward change bound (uA)",f"{float(wiggle/micro):.6f}","< 0.5")
    print("  Four feeds and extras fit (mA)",f"{float(lower/milli):.6f}",f"{float(upper/milli):.6f}")


def recharge():
    # U'=(Vs-U-RL)/((R+r)C), a stable first-order equation.
    # After the switch all remaining demands including leakage total <= 50 uA.
    a=S-dev-RR[1]*off
    b=S+dev
    k=Tr/((RR[1]+ESR)*C[1])
    factor=1/sum(k**j/factorial(j) for j in range(25))
    assert a-(a-lo)*factor>initial[0]
    high_i=(S+dev-lo+ESR*L[1])/RA[0]
    assert initial[1]-Ta*(L[0]-high_i)/C[1]<a
    # Starts below the lowest equilibrium, so U never exceeds b.
    assert b<initial[1]
    assert initial[1]>b>a>lo
    # U(t) >= min(U(s),a) for t>=s. Hence U(s)-U(t)<=b-a.
    # This coarse bound accounts also for backflow at the start of charging.
    adverse=(2*dev+(b-a)+ESR*off)/RR[0]+2*er
    upper=(S+dev-lo+ESR*off)/RR[0]+er
    assert upper<capR*qr
    assert adverse<qr/2
    print("Recharge      U final certified interval (V)",
          f"{float(a-(a-lo)*factor):.7f}",f"{float(b):.7f}")
    print("  Largest upward change bound (mA)",f"{float(adverse/milli):.6f}","< 1")
    print("  Observed upper current bound (mA)",f"{float(upper/milli):.6f}")


def alphabet(f):
    return comb(Ta*f+capA,capA)*comb(Tr*f+capR,capR)


def accounting():
    print("Sample rate (Hz)   monotone bits   unordered one-change flags")
    for f in (2_500_000,20_000_000,100_000_000,200_000_000,400_000_000):
        z=alphabet(f)
        flags=(Ta*f+1)**capA*(Tr*f+1)**capR
        assert z<=flags
        print(f"{f:>16}   {(z-1).bit_length():>13}   {(flags-1).bit_length():>26}")
    f=2_500_000
    z=alphabet(f)
    assert 2**493<z<2**494
    assert (Ta*f+1)**capA*(Tr*f+1)**capR<2**640
    assert alphabet(200_000_000)<2**640<alphabet(400_000_000)
    assert (z<<146)<2**640
    # Import the conditional theorem's constants, not any physical source claim.
    p=1-Q(1,2**64)
    for ell,target in ((494,221),(640,148)):
        assert 15**2 * Q(2**(4864+352+ell+23+2*target),2**6183)<p*p
    print("PASS  494 bits for 300000000 output codes, 146 bits remain within 640")
    print("PASS  Conditional distance < 2^-221 at 494 bits or < 2^-148 at 640 bits")


def negative():
    # A memoryless quantizer with a 0.5 uA boundary and ordinary positive ESR.
    # Histories with arbitrary binary loads, fixed public start, zero meter error.
    R=10000
    r=ESR
    low,high=Q(".0022"),Q(".0028")
    centre=(low+high)/2
    u0=S+r*centre-(R+r)*qa/2
    assert initial[0]<u0<initial[1]
    elapsed=Q(6400,2_500_000)
    droop=elapsed*high
    assert L[0]<=low<high<=L[1]
    assert 0<(S-u0+r*low)/(R+r)
    assert (S-u0+droop+r*low)/(R+r)<qa/2
    assert (S-u0+r*high)/(R+r)>qa/2
    assert (S-u0+droop+r*high)/(R+r)<qa*Q(".75")
    assert (S-u0+droop+r*high)/(R+r)<low
    print("CONTROL  2^6400 feasible 1 uA memoryless code histories at U0 =",float(u0))
    print("         The proposed hysteretic monitor stays at zero throughout that prefix")


def controls():
    # Exhaust every word on a tiny grid. The count includes tied sample dates.
    for n,h in product(range(1,6),range(1,5)):
        count=sum(all(x<=y for x,y in zip(word,word[1:]))
                  for word in product(range(h+1),repeat=n))
        assert count==comb(n+h,h)
    print("PASS  All 20 small monotone-word counts")


if __name__=="__main__":
    operation()
    recharge()
    accounting()
    negative()
    controls()
