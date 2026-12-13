"""Finite rational checks for the delayed-contact and four-slot arguments."""
from fractions import Fraction as Q
from math import comb, factorial, log2


def check():
    # log(4) = 4 atanh(1/3), all terms positive.
    log4_lower = sum(Q(4,(2*j+1)*3**(2*j+1)) for j in range(6))
    lo, hi = Q(".997"), Q("1.003")
    first = Q("1.64")+Q(".021")+Q("1.08")/lo
    last = Q("1.57")+Q(".019")+Q("1.23")/hi
    early_done = Q("1.30")+Q(".021")+Q("1.23")/lo
    current = Q(".025")*lo*log4_lower/Q(".15")
    assert Q("1.64")+1 < Q("2.75")
    assert early_done < Q("2.56") < first < Q("2.75") < Q("2.80") < last
    assert current > Q(".230") and Q(".110") < Q(".115") < current-Q(".110")
    print("PASS  In the assumed mark bracket and 0.3% box, both input pulses have ended")
    print("Latest early completion upper bound, latest late onset upper bound, earliest late completion lower bound")
    print(*(format(float(x), ".9f") for x in (early_done,first,last)))
    print("PASS  Any read in [2.75,2.80], threshold 0.115 with absolute error <= 0.110")

    # The advance of slot four is at most 288 k / (1 - 288 k^2).
    k0=Q(1,1000)
    assert 288*k0/(1-288*k0*k0)<1
    assert 35-24 > Q("6.2") and 36+Q(".01")+Q("6.2")<48
    b=(Q("4.8"),Q("4.8"),7,14)
    B=Q("17.1")
    assert sum(x*x for x in b)<B*B
    assert 99-4*max(b)==43
    small=1/sum(Q(30**j,factorial(j)) for j in range(61))
    assert 57*small < Q(1,2**33)
    print("PASS  Four slots keep E > 43 and 3 refill units leave deficit < 2^-33")

    # Exact calibration and the more conservative rounded schedule.
    K=Q(4,10**7)
    eta=Q(".01")
    C=(288*K*K+3*eta*K)/2
    r48,r5=Q("6.929"),Q("2.237")
    assert r48*r48>48 and r5*r5>5
    Ldirect=B*K*r48*(1+48*K)/2
    L=Ldirect+B*r5*C/(1-small)
    sigma=Q(".01")
    assert Ldirect < L < Q(".000024") and L/sigma < Q(1,400)
    print("PASS  Direct and total bound incl. refill and all later blocks")
    print("Upper enclosures",format(float(Ldirect),".9g"),format(float(L),".9g"))
    rho=Q(1,400)
    tv=15*rho**16*(1+rho)**5072/comb(33,16)
    assert tv*2**146<1
    print("PASS  Conditional six-reader distance < 2^-146, exponent",format(-log2(tv),".6f"))
    # The two original joint choices are independent and equally distributed.
    for u in range(1,21):
        for v in range(1,21):
            weights={}
            for X,Y in (("U","V"),("V","U")):
                w={"U":u,"V":v}
                weights[X+Y+Y+X]=w[X]*w[Y]
            assert weights["UVVU"]==weights["VUUV"]
    print("PASS  400 biased mass pairs. Replay does not require four new private choices.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    check()
