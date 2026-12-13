"""Rational sufficient conditions for the timing, feeder and observation models."""
from fractions import Fraction as Q
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Enable assertions")


def exp_bounds(x, n=18):
    assert x >= 0 and x < n+2
    low = sum(x**j/factorial(j) for j in range(n+1))
    return low, low + x**(n+1)/factorial(n+1)/(1-x/(n+2))


def minus(x, upper):
    return 1/exp_bounds(x)[1-upper]


def response(age, upper):
    # a/(a-1/2) is decreasing, the exponential difference is increasing in a.
    t = Q(age)
    a, b = Q("1.38629436"), Q("1.38629437")
    if upper:
        a, b = b, a
    return b/(b-Q(".5")) * (minus(t/2, upper) - minus(a*t, 1-upper))


def timing():
    # log 4 and the slow recovery duration
    a, b = Q("1.38629436"), Q("1.38629437")
    assert exp_bounds(a)[1] < 4 < exp_bounds(b)[0]
    assert exp_bounds(Q(".832")*Q("1.1"))[1] < Q("2.5") < exp_bounds(Q(".834")*Q("1.1"))[0]
    assert a/4 > minus(Q(".5"), 1)/2
    low = Q("1.2")*exp_bounds(Q(".59999"))[0]
    high = Q("1.2")*exp_bounds(Q(".60009"))[1]
    assert high*response(".451", 1) < Q(".9") < low*response(".452", 0)
    assert Q(".3")*exp_bounds(Q("1.19999"))[0] > Q(".995")
    assert Q(".3")*exp_bounds(Q("1.20009"))[1] < Q(".997")
    early, late = (Q("1.195"), Q("1.230")), (Q("1.595"), Q("1.630"))
    for v, (l, r) in zip((Q(".74"), Q("1.14")), (early, late)):
        assert l <= v-Q(".005")+Q(".451")+Q(".01")
        assert v+Q(".005")+Q(".452")+Q(".03") <= r
    # Exit-only decoder on the same time scale, using a fixed reference.
    clock=Q("1.22")
    first=Q(".18")-Q(".01")-Q(".025")
    last=Q(".18")+Q(".01")+Q(".025")
    assert first==Q(".145") and Q(".36")-last==first
    assert clock+first-early[1]==Q(".135")
    assert late[0]-clock-last==Q(".160")
    assert clock+Q("1.50")+first==Q("2.865")>late[1]+1
    print("PASS  Conditional fixed 1.22 clock for exit read, early/late slack at least 0.135/0.160")
    for (l, r), (x, y), left, right in (
        (early,early,"1.728","1.766"), (early,late,"1.978","2.018"),
        (late,late,"2.128","2.166")):
        u, v = Q(left), Q(right)
        assert u-max(r,y) > Q(".042") and v-min(l,x) < 1
        assert Q(".997")*(response(u-l,1)+response(u-x,1)) < Q(".9")
        assert Q(".995")*(response(v-r,0)+response(v-y,0)) > Q(".9")
    # First reference 1.440 +/- .001, second 3.900 +/- .001.
    # G's normal reopening lies in (3.722,3.727).
    assert Q("1.439")+Q(".451")+1+Q(".832") == Q("3.722")
    assert Q("1.441")+Q(".452")+1+Q(".834") == Q("3.727")
    assert low*response(".379",0)+Q("3.988")*response(".024",0) > Q(".9")
    assert Q("1.766")+Q(".68")+1 < Q("1.728")+Q(".01")+1+Q(".832")
    assert Q("1.978")+Q(".01") > Q("1.893")
    assert Q("2.018")+Q(".68")+1 < Q("3.722")
    assert Q("2.166")+Q(".03")+1 < Q("3.722")
    assert Q("2.128")+Q(".66")+1-Q("3.727") == Q(".061")
    assert Q("2.166")+Q(".68")+1-Q("3.722") == Q(".124")
    assert Q("4.012")*(exp_bounds(b*Q(".124"))[1]-1)/4 < Q(".19")
    assert high*response(".2",1)+Q(".19") < Q(".9")
    floor = low*response(".404",0) + Q("3.988")*a/4*Q(".061")*minus(Q(".583")/2,0)
    assert floor > Q(".9")
    assert Q("1.82")+Q(".024") < Q("1.88") < Q("1.89")-Q(".004")
    assert Q("4.305")+Q(".024") < Q("4.343") < Q("4.35")-Q(".004")
    assert Q("4.353")+1+Q(".834") < Q("6.2")
    # Private sensor timing and lower bound on the late ERROR current.
    assert early[1]+Q(".021")+Q("1.23")/Q(".997") < Q("2.76")
    assert late[1]+Q(".021")+Q("1.08")/Q(".997") < Q("2.76")
    assert late[0]+Q(".019")+Q("1.23")/Q("1.003") > Q("2.80")
    assert Q(".025")*Q(".997")*a/Q(".15") > Q(".230")
    assert 4*Q("1.961")+2*Q("1.668")+Q("1.8")+Q(".45")*(Q(".452")+Q(".631")) < 14
    assert 2*Q("1.961")+Q("1.668")+Q(".9")+Q(".45")*(Q("2.018")-early[0]) < 7
    assert Q("1.961")+Q("1.668")+Q(".9")+Q(".45")*Q(".452") < Q("4.8")
    print("PASS  Hybrid router tolerates a 0.02-unit launch delay on each route")
    print("PASS  Original public decoder, extra date error [-0.004,0.024], private sample 2.78 +/- 0.02")


def energy():
    # Inner work, unreported local overhead, minimum feeder plateau.
    for b, overhead, rate in ((Q("4.8"),Q(".2"),1), (7,Q(".5"),Q("1.5")), (14,1,3)):
        budget = b+overhead+Q(".01")
        assert budget <= Q("15.01") < 16
        assert budget < (Q("11.96")-Q("6.8"))*rate
    # In the last part of the slot the idle rate may be anywhere in [9,11].
    tail = Q("15.01")*minus(Q("5.4"),1)
    assert tail < Q(".068") and 11*tail+Q(".1") < 1
    assert Q("6.8")+tail/Q(".1") < Q("7.48")
    assert 11*Q("15.01")/exp_bounds(9*Q("5.76"),120)[0] < Q(".01")
    assert Q("15.01")/exp_bounds(9*Q("5.78"),120)[0] < Q(1,2**71)
    draw = Q("6.5")*(4*Q("5.16")+Q(".01")*(51-4*Q("5.16")))
    assert draw == Q("136.1334")
    assert Q("15.01")*11+Q(".1") < 166
    assert 166*Q(".00001")+Q(".0005") < Q(".005")/2
    print("PASS  Conditional quantizer example, 166 x 10^-5 + 0.0005 below half a 0.005 bin")
    print("PASS  16 units per feeder, public plateau [6.8,11.96], minimum slot 11.98")
    print("PASS  Native terminal deficit < 2^-71 or exact zero with a separate capped top-up")
    print("Public input per four-slot block on four rails",float(draw),"model units")


def lower(m, p, k, bits):
    assert 0 < k < m*p
    a, b = p.numerator, p.denominator
    assert ((m*a)**k*(m*(b-a))**(m-k) << bits) < (b*k)**k*(b*(m-k))**(m-k)


def accounting():
    # Leave one link out. Use the asymmetric source of the rejection-order note.
    assert 14*(10239//2) == 71666
    lower(71666, (Q(63,64)*Q(5,8))**3, 14000, 424)
    lower(28000, Q(3,32), 1800, 229)
    assert 2**(6703+56*14+200)*29**28000 < 32**28000 * 7**1800
    p = 1-15*(Q(1,2**160)+Q(1,2**6478))
    # Weight, acceptance and private period costs use the previous certificate.
    abort = (Q(4,5*2**141) + 15*Q(1,2**237) + Q(1,2**200)
             + 15*(Q(2,2**424)+Q(1,2**229)+Q(1,2**200)) + 1-p)
    assert abort < Q(1,2**141) and 660*2**134 < p*2**144
    for ell, helper, bits in ((674,352,144), (640,352,161), (960,0,177), (1026,0,144)):
        assert 15**2 * Q(2**(4864+helper+ell+2*bits),2**6186) < p**2
    for count, allowance in ((81920,51),(208896000,26)):
        terms = sum(comb(count,j)*2**j for j in range(allowance+1))
        assert terms < 2**674 < terms+comb(count,allowance+1)*2**(allowance+1)
        print("PASS  At most",allowance,"unknown +/-1 departures in",count,"readings fit 674 bits")
    print("PASS  Fifteen 14-link seeds. Asymmetric source abort < 2^-141, confirmation < 2^-134")
    print("PASS  Conditional key distance < 2^-144 at 674 meter bits with correction")
    print("PASS  640 meter bits with correction give < 2^-161. 960 with exact local choices give < 2^-177")


if __name__ == "__main__":
    timing()
    energy()
    accounting()
