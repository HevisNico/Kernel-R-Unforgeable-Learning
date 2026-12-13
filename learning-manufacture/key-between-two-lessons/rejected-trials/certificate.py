"""Conservative rational constants for the four-slot channel and link bounds."""
from fractions import Fraction as Q
from math import comb, factorial, log2
from link import BLOCKS, DEG, FIELD_BITS, LINKS, M, N, PUBLIC, WMIN


def physical():
    K=Q(".0004")
    b=Q("17.1")
    assert b*b > 2*Q("4.8")**2+7**2+14**2
    # Slot-local translations in the reference device
    a,c=Q(".625"),Q(".325")
    assert a*a>Q(".39") and c*c>Q(".105")
    sensor,slow,ready,net=Q("1.961"),Q("1.668"),Q("1.308"),Q(".408")
    assert Q(".9")+Q(".45")*Q(".905") < ready and ready-Q(".9")==net
    main=Q("1.884")
    assert main*main > Q(".905")*ready**2+12*net**2
    tx=Q("4.8")*a
    gate=2*sensor*c
    receiver=2*sensor*a+slow*c+main
    B=Q("6.60")
    assert 2*tx**2+gate**2+receiver**2<B*B
    C=(288*K*K+Q(".03")*K)/2
    D=net+Q("6.2")*K*b
    assert D<Q(".451")
    q=1/sum(Q(30**j,factorial(j)) for j in range(61))
    assert 57*q<Q(1,2**33)
    assert Q("2.237")**2>5
    L=B*K+Q("2.237")*C*D/(1-q)
    sigma=Q(".01")
    assert L<Q(".00267") and L/sigma<Q(".27")
    print("PASS  Four-slot coefficient bound, k <= 0.0004 and start offsets <= 0.01")
    print("Norm enclosure",format(float(L),".10g"),"L/sigma < 0.27 at sigma >= 0.01")
    print("PASS  Three idle units, all terminal deficits < 2^-33 under the stated model")


def privacy():
    # log 2 = 2 atanh(1/3), positive lower sum.
    lower=sum(Q(2, (2*i+1)*3**(2*i+1)) for i in range(8))
    assert N*Q(".27")**2 < 674*lower
    assert comb(N,WMIN-1)<(1<<6250)<=comb(N,WMIN)-(1<<65)
    assert N==6400 and WMIN==2638 and PUBLIC==6543
    gap=6250-64-674-DEG-FIELD_BITS-M
    assert gap==296
    safe=1-Q(2**65,2**PUBLIC)
    assert len(LINKS)*2**144 < 2**(gap//2)*safe
    assert (N-1)//FIELD_BITS==44
    assert len(LINKS)*44*2**134 < (2**FIELD_BITS)*safe
    print("PASS  Weight interval [2638,3762], at least 2^6250 possibilities per admitted weight")
    print("PASS  Conditional six-reader distance < 2^-144 including the public period screen")
    print("PASS  Passive wrong correction passing all checks < 2^-134")


def left(n,p,k):
    # Bound Pr(Bin(n,p) <= k) using a decreasing ratio from the last term.
    ratio=k*(1-p)/((n-k+1)*p)
    assert 0<ratio<1
    return comb(n,k)*p**k*(1-p)**(n-k)/(1-ratio)


def yield_bound():
    # Illustrative IID tapes, lower p=1/4 and upper p=3/4 before complementation.
    p=Q(3,8)
    short=15*left(BLOCKS,p,N-1)
    weights=30*left(N,Q(1,2),WMIN-1)
    # Sufficient event for this bound only. The protocol uses every rejection.
    scarce=15*left(BLOCKS,1-p,10999)
    seed=left(15*5500,Q(18,100),PUBLIC-1)
    abort=short+weights+scarce+seed+15*Q(2**65,2**N)+Q(2**65,2**PUBLIC)
    assert 2**140*abort<1
    print("PASS  IID source gates only, abort probability upper bound < 2^-140")
    print("Negative log2 of bound",format(-log2(abort),".6f"))
    print("Four-slot block budget",15*BLOCKS,"previous",15*81920)
    print("Accepted inputs per link",N,"post-map bits",M,"public bits pooled",PUBLIC)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    physical()
    privacy()
    yield_bound()
