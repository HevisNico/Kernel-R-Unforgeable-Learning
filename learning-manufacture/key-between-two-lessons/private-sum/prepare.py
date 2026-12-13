"""Independent double-precision guard replay of the common pilot sequence.

This checks the three active sensors, main charge, timing, doses and recovery.
The analytic power bound is in guards.py. This program never infers
exact equality from a floating-point difference.
"""
from functools import lru_cache
from itertools import product
from math import exp, log
from guards import require

a = log(4)
eps = 1e-5
r, rm = .1, .025


def h(t):
    return a/(a-.5)*(exp(-t/2)-exp(-a*t))


def crossing(f):
    left, right = 0., 1.
    require(f(left) < 0 < f(right), "missing contact")
    for _ in range(60):
        m = (left+right)/2
        if f(m) < 0:
            left = m
        else:
            right = m
    return (left+right)/2


@lru_cache(maxsize=None)
def cycle(signs, initial_m_offset):
    m, lm, ls, le = [1+.003*s for s in signs]
    M = (1-rm)/h(.02)*m
    mark = crossing(lambda u: rm + initial_m_offset*exp(-u/2)+M*h(u)-1)
    silent = mark+log(1.25)/(lm*log(1.25)/.02)
    error = silent+log(8)/(ls*log(8)/1.06)
    done = error+log(.1/.025)/(le*a/.15)
    require(.019 < mark < silent < .042 and 1.095 < error < done < 1.26,
            "sensor event order")
    return mark, silent, error, done


@lru_cache(maxsize=None)
def fire(G, offset):
    f = crossing(lambda u: r+offset*exp(-u/2)+G*h(u)-1)
    require(.451 < f < .452, "pilot latency")
    return f


def birth(choice, rates, t):
    if choice == "error":
        le = a/.15*(1+.003*rates[-1])
        require(log((rm+eps)/rm)/le < .001 < t, "initial ERROR")
        return 0., 8*eps
    return choice*eps*exp(-t/2), 0.


def run():
    corners = list(product((-1,1), repeat=4))
    starts = (-1,1,"error")
    count = 0
    for A,B,C in product(corners,repeat=3):
        for trial in range(6):
            count += 1
            rates = (A,B,C)
            first = (2,26,98)
            birth_modes = [starts[(trial+i)%3] for i in range(3)]
            initial = [birth(mode,p,t) for mode,p,t in zip(birth_modes,rates,first)]
            signs = [1 if (i+trial)%2 else -1 for i in range(3)]
            caps = [4*(1+.003*j) for j in signs]
            offsets = [item[0] for item in initial]
            gains = [g*exp(s*eps+item[1]) for g,s,item in zip((.3,.3,1.2),signs,initial)]
            q = signs[0]*eps*exp(-1)
            b = .08+signs[1]*eps
            for i in (0,1,0,1,2):
                cycle(rates[i],offsets[i])
                require(r + abs(q)+gains[i]*h(1) < 1, "training silence")
                q = (q*exp(-.5)+gains[i]*h(1))*exp(-23/2)
                require(abs(q)<eps, "residual before next training input")
                offsets[i] = 0.
                gains[i] *= exp(8*(.1-.025))
                require(gains[i] < caps[i], "no training clip")
            for j in range(11):
                f = fire(gains[2],q)
                _, s, e, y = cycle(C,0.)
                require(s < f < e < y < f+1, "central protected")
                m,s,e,y = cycle(A,0.)
                require(f < .65+m < .65+s < f+1, "full MARK")
                b = min(1.1,b+.1)
                require((b == 1.1) == (j==10), "recovery cap")
                reopen = f+1+log(2.5)/b
                require(.65+y < reopen < 13, "protected side ERROR")
                q = 0.
            require(all(.995 < g < .997 for g in gains[:2]), "receiver ready")
            # The receiver waits here. Only the public stage gets the next three pairs.
            for j in range(3):
                f = fire(gains[2],0.)
                reopen = f+1+log(2.5)/b
                for i in (0,1):
                    _,s,e,y = cycle(rates[i],0.)
                    require(f<1.24 and 2.24 < reopen < 1.24+e < 1.24+y < 24, "tail training")
                    gains[i] = min(caps[i],gains[i]*exp(.6))
                    require((gains[i]==caps[i]) == (j==2), "cap projection")
    print("PASS ",count,"preparations, all 4096 triples of sensor corners, six birth fixtures each")
    print("PASS  Five silent inputs, 11 recovery pilots, three extra gate pilots")
    print("PASS  Receiver gains in (0.995,0.997), gate side gains at their own caps")


if __name__ == "__main__":
    run()
