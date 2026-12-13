"""Two public probes before the receiver sees any private choices."""
from itertools import product
from native import (n, exp, a, h, outer, receiver, deficit, require,
                    TOL, mp, moment, root, LIMIT, ZERO)


def solve(rows):
    (l,m,r),(u,v,w) = rows
    det = l*v-m*u
    require(det != 0, "singular test pair")
    return (r*v-m*w)/det,(l*w-r*u)/det


def probe(p,q):
    # Measurements are taken at slot start and at the end of FAST.
    # The next slot starts 12 units after the previous start.
    y0 = n("23.5")
    for ta,tb in ((n(".22"),n(".61")),(n(".61"),n(".22"))):
        f,parts = receiver(p,q,ta,tb)
        short = [s for s in parts if s.start < f+1]
        yf = deficit(short,f+1,y0)
        yield ta,tb,f,y0,yf
        y0 = deficit(parts,n(12),y0)


def identify(rows):
    # This function is given only pulse dates, crossing dates and two
    # reserve deficits per run. It has no cell object or sensor parameters.
    g,k = solve([(h(f-ta),h(f-tb),LIMIT) for ta,tb,f,_,_ in rows])
    fast = a*mp.expm1(10-a)/(10-a)
    D = lambda g,t: g*a/(10-a)*(exp(-a*t)-exp(-10*t))
    linear = []
    for ta,tb,f,y0,yf in rows:
        u,v = f-ta,f-tb
        z = exp(10)*yf-exp(-10*f)*y0-fast-D(g,u)-D(k,v)
        linear.append((exp(-10*u),exp(-10*v),z))
    U,V = solve(linear)
    return g,k,U,V


def clocks(g,k,U,V):
    def w(g,U,u):
        return U*exp(-10*u)+g*a/(10-a)*(exp(-a*u)-exp(-10*u))
    t = n(".78")
    s = root(lambda x: g*h(t)+k*h(x)-LIMIT, n(".388"))
    target = w(g,U,t)+w(k,V,s)
    def eq(u,v):
        return k*h(u)+g*h(v)-LIMIT, (w(k,V,u)+w(g,U,v))/target-1
    u,v = mp.findroot(eq,(t,s),tol=n("1e-82"),verify=True)
    require(n(".70")<u<n(".86") and n(".365")<v<n(".422"), "fitted delays")
    return (1-t,1-v),(1-u,1-s)


def main():
    corners = [outer(*v) for v in product((-1,1), repeat=5)]
    high = [ZERO]*4
    cases = 0
    for p,q in product(corners,repeat=2):
        data = list(probe(p,q))
        fit = identify(data)
        gold = p.gain,q.gain,moment(p),moment(q)
        worst = max(abs(x/y-1) for x,y in zip(fit,gold))
        ca,cb = clocks(*fit)
        f,w = receiver(p,q,ca[0],cb[1])
        g,z = receiver(p,q,ca[1],cb[0])
        diff = abs(deficit(w,n(3))-deficit(z,n(3)))
        high = list(map(max,high,(worst,abs(f-1),abs(g-1),diff)))
        cases += 1
    require(max(high)<TOL, "two probe replay")
    print("PASS ",cases,"ordered devices, each fitted from exactly two public probes")
    print("Max relative parameter error =",mp.nstr(high[0],8))
    print("Max mixed FIRE error =",mp.nstr(max(high[1:3]),8))
    print("Max mixed reserve difference at 3 =",mp.nstr(high[3],8))
    p,q = outer(0,0,0,0,-1),outer(0,0,0,0,1)
    left,right = list(probe(p,p)),list(probe(q,p))
    require(all(l[2]==r[2] for l,r in zip(left,right)), "same FIREs")
    require(moment(p)!=moment(q) and any(l[4]!=r[4] for l,r in zip(left,right)), "different work")
    print("CONTROL  Changing only one ERROR rate preserves both FIRE dates and changes the energy samples")


if __name__ == "__main__":
    main()
