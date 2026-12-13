"""Small exact version of the distance calculation, including a failure control."""
from fractions import Fraction as Q
from link import systematic


def exact():
    # Eight private bits, fixed weight 4. A public helper is the parity
    # of positions 0 and 1. Binary noise flips each raw bit with probability 3/8.
    n,m=8,2
    xs=[x for x in range(256) if x.bit_count()==4]
    noises=[3**j*5**(8-j) for j in range(9)]
    likelihood=[[noises[(x^y).bit_count()] for x in xs] for y in range(256)]
    denom=len(xs)*8**8*(1<<(n-1))
    dist=[0,0]
    for seed in range(1<<(n-1)):
        z=[systematic(x,seed,n,m) for x in xs]
        # The second public helper is deliberately selected after seeing the seed.
        helpers=[[(x&3).bit_count()&1 for x in xs],[a&1 for a in z]]
        for j,h in enumerate(helpers):
            bins=[4*a+b for a,b in zip(h,z)]
            for row in likelihood:
                mass=[0]*8
                for pos,y in zip(bins,row):
                    mass[pos]+=y
                for k in (0,4):
                    total=sum(mass[k:k+4])
                    dist[j]+=sum(abs(4*a-total) for a in mass[k:k+4])
    good,bad=[Q(t,8*denom) for t in dist]
    # The reference distribution on noise outputs is uniform.
    # Per coordinate sum_y f(y|x)^2 / (1/2) is 17/16.
    square=Q(2**(m+1),4*len(xs))*Q(17,16)**8
    assert 0<good**2<=square<Q(1,4)<=bad**2
    print("PASS  Exhaustive 70 inputs, 256 noisy observations, 128 seeds and two helper laws")
    print("Seed-independent helper TV",good,"squared bound",square)
    print("CONTROL  Choosing the helper as the first output bit gives TV",bad)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    exact()
