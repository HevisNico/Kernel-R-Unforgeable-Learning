"""Hybrid loads and a finite feeder. The supply interface is a model addition."""
from itertools import product
from math import exp, fsum
import sys
import bridge as ref


def upper_finish(work, residual, t, rate, k=10., topup=False):
    # Before the plateau, ignore all external input for an upper bound
    # on feeder debt. During the plateau the load is below the input.
    def inner(delta):
        if not topup:
            return residual * exp(-k*delta)
        return max(0.,(residual+.1/k)*exp(-k*delta)-.1/k)
    return max(0.,work-inner(t)-rate*t), inner(t)


def last_empty(work, residual, rate, k, topup):
    start, end = 0., 5.16
    assert upper_finish(work,residual,end,rate,k,topup)[0] == 0
    for _ in range(52):
        m = (start+end)/2
        if upper_finish(work,residual,m,rate,k,topup)[0] > 0:
            start = m
        else:
            end = m
    return 6.8+end


def run(base):
    ref.prepare(base)
    rails = (1.,1.,1.5,3.)
    limits = (4.8,4.8,7.,14.)
    aux = (.2,.2,.5,1.)
    jobs = 0
    last, mass, tail = 0., 0., 0.
    # All device corners in the original discrete fixture, all four input pairs,
    # four public slot timing patterns, three pump rates and four rails.
    for device in product((-1,1), repeat=7):
        hw = ref.profiles(device)
        for profile in hw.values():
            for i,parts in enumerate(profile.parts):
                assert profile.costs[i] < limits[i]
                work = profile.costs[i]+aux[i]+.01
                for k in (9.,10.,11.):
                    z = .01*exp(-k*6.8)+ref.cells.load(parts,k,6.8)
                    assert 0 < k*z+.1 < rails[i] and z < work < 16
                    # At t=6.8 the total debt is <= work. The exact inner
                    # share is z. Check native and clamped endings separately.
                    for top in (False,True):
                        debt,remaining = upper_finish(work,z,5.16,rails[i],k,top)
                        assert debt == 0 and remaining < 2**-70
                        if top:
                            assert remaining == 0
                        last = max(last,last_empty(work,z,rails[i],k,top))
                        jobs += 1
                    mass = max(mass,work)
                    tail = max(tail,z*exp(-k*5.18))
    assert last < 11.96 and tail < 2**-71
    print("PASS",jobs,"rail endings at 128 devices, four skews and three pump rates")
    print("Worst debt upper bound with auxiliary allowance",f"{mass:.6f}",
          "latest certified clearing time in fixture",f"{last:.6f}")
    # Stress with all inner work concentrated at the last allowed moment.
    # No actual cell is claimed to generate this limiting waveform.
    for b,a,r in zip(limits,aux,rails):
        z = b*exp(-9*.6)+.01*exp(-9*6.8)
        assert 11*z+.1 < r
        for top in (False,True):
            assert last_empty(b+a+.01,z,r,9,top) < 11.96
        # The total input on a deliberately shortened plateau cannot meet
        # this load, even if none was spilled and the feeder started full.
        short_input = r*(4.5+.01*(11.98-4.5))
        assert b+a-short_input-b*exp(-9*5.78)>0
    print("PASS Concentrated late load within bounds. A 4.5-unit plateau can leave debt")
    # Same visible sums. Different native pump record at an early time.
    hw = ref.profiles((1,-1,-1,1,1,-1,1))
    u,v = hw[0,0,1], hw[0,1,0]
    assert u.public == v.public
    native = [10*ref.cells.load(w.parts[0],10.,.90) for w in (u,v)]
    assert native[0]>0 and native[1]==0
    # With a reset after each slot the local spill balances that slot's
    # work. Inspect the second slot before four-slot cancellation.
    def load(a):
        return [x.costs[2] for x in ref.scenario(hw,a,a)]
    gap = abs(load(0)[1]-load(1)[1])
    overall = abs(fsum(load(0))-fsum(load(1)))
    assert gap > .009
    print("CONTROL Native pump traces differ. Receiver work gap, second slot", f"{gap:.8f}",
          "whole block",f"{overall:.6g}")


if __name__ == "__main__":
    if len(sys.argv)!=2:
        raise SystemExit("Pass key-between-two-lessons")
    run(sys.argv[1])
