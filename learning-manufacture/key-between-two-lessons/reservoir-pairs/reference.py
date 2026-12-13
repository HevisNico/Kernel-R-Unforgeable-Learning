"""Cross-check against a trusted checkout of PR 64 at 3edf6fd.

The sensor model and original fields are imported only after digest checks.
No repository or Internet access is needed for the standalone demos.
"""
import csv
from hashlib import sha256
from pathlib import Path
from random import Random
from itertools import product
import sys
import six
from cells import need, slot, PHASES

HASHES = {
    "private-sum/native.py": "2f294d97f5ee71738fcf4064be05d25ecb6e08048a6336481e458e6357a0b3b9",
    "private-sum/guards.py": "b022908b306b782929b59a1f5db036a10874307b066ea5dcf9287373931847e5",
    "without-issuer/model.py": "59f6c4ae990eafe672b2e6b90e3eb13785894f44de238d2c0d6bbd59e07dd212",
    "without-issuer/check.py": "5aa668d73b032494c42e847d0a42ee91ed95356316b8c773b0174a107a014b7d",
    "interval.py": "ca373ccc478c29c46cb4bb81bdfd10117b5cd2e059253ddb0a8990e3c2408fce",
    "moments.py": "7b1fc9fe7dd4a81ae2803546fd4c6656526970f44f23fa56df54c517c797eaf6",
    "first-difference/t4.tsv": "321a33a35c7c106366a64827cbbbbadc74808bfebb1c47e4ab15e444e398784b",
}


def source_control(file):
    # The fifth-pulse flag in groups of four successive simulated devices.
    # This is fixed public data. It has no entropy conditional on the file.
    groups={}
    with file.open() as f:
        for r in csv.DictReader(f,delimiter="\t"):
            groups.setdefault(r["id"].split("_r")[0],[]).append(int(r["word"][4]=="F"))
    accepted,total,unused=0,0,0
    for word in groups.values():
        unused+=len(word)%4
        for j in range(0,len(word)-3,4):
            a,b,c,d=word[j:j+4]
            total+=1
            accepted+=int(a!=b and c!=d and a!=c)
    need(accepted<six.BITS,"short fixture")
    print("CONTROL  T4 public fifth flags,",total,"groups,",accepted,"passes,",unused,"unused, zero private entropy")


def test_fields(ref):
    material,aux=six.experiment(Random(20261213).getrandbits)
    keys={}
    for e in six.LINKS:
        raw=six.read(aux[1][e],aux[3][e])
        keys[e]=ref.derive(raw[:512])
        need(tuple(keys[e])==material[e][:3],"PR 64 masks")
    key,board,lab=six.agree(material)
    q=six.qwords(material)
    wire=ref.board(q,keys)
    need(b"".join(board)==wire,"PR 64 public rows")
    need(ref.diagnostic(key,keys)==lab,"PR 64 comparisons")
    need(ref.tags(wire,keys)==six.tags(material,board),"PR 64 tags")
    need(all(ref.recover(i,q[i],wire)==key for i in six.READERS),"PR 64 recoveries")
    print("PASS  PR 64 masks, public rows, lab comparisons, 60 tags and six recoveries match")


def model(n):
    r=n.n
    def energy(w):
        return sum(B*(v-u) if k==0 else -B*n.mp.expm1(-k*(v-u))/k for u,v,B,k in w)

    def tx(index,start):
        port=n.gate(index)[0]
        f=n.root(lambda u: port.gain*n.h(u)-n.LIMIT,r(".4515"))
        return f, n.offset([*port.parts,n.drive(port,n.ZERO,f),*n.protected(f)],start)

    err=0
    for indexes in product((-1,1),repeat=7):
        a,b,i,j,k,x,y=indexes
        p=n.outer(i,i,-i,i,i)
        q=n.outer(j,j,-j,j,j)
        gate=n.gate(k,x,y)
        for bits in PHASES:
            t,u=[r((".75","1.14")[v]) for v in bits]
            fA,Wa=tx(a,t)
            fB,Wb=tx(b,u)
            f,Wr=n.receiver(p,q,t+fA+r(".01")-1,u+fB+r(".03")-1)
            out,Wg=n.public_stage(gate,f)
            candidate=slot(bits,indexes)
            gold=list(out)+[f]+[energy(z) for z in (Wa,Wb,Wr,Wg)]
            observed=[z-1 for z in (*candidate.public,candidate.internal)]+list(candidate.costs)
            err=max(err,max(abs(float(s)-t) for s,t in zip(gold,observed)))
    need(err<1e-11,"native slot disagreement")
    print("PASS  512 four-cell profiles against 90-digit sensor model, max absolute error",format(err,".4g"))

    # Alternative B keeps the native energy field. An isolated feeder
    # supplies the ordinary pump. This test checks all four energy ledgers.
    worst=0
    maximum=0
    tiny=[]
    for i,j,k,x,y,z in product((-1,1),repeat=6):
        p,q=n.outer(i,i,j,k,x),n.outer(j,y,k,x,z)
        A,B=n.calibrate(p,q)
        gate=n.gate(k,x,y)
        schedule={}
        for port,delays,arrival in ((i,r(".01"),A),(j,r(".03"),B)):
            f=tx(port,r(0))[0]
            t=1+arrival[0]-delays-f
            d=arrival[1]-arrival[0]
            eta=n.mp.log1p(n.mp.expm1(10*d)*n.exp(-30))/10
            tiny.append(eta)
            schedule[delays]=((t,t+3+eta),(t+d,t+3))
        views=[]
        for a,b in [(0,1),(1,0)]:
            W=[]
            for port,delay,val in ((i,r(".01"),a),(j,r(".03"),b)):
                s1,s2=schedule[delay][val]
                need(s1>=0 and s2-s1>r("2.29"),"TX recovery")
                c,w1=tx(port,s1)
                _,w2=tx(port,s2)
                need(s1+c<2<s2+c,"fixed routing window")
                W.append(w1+w2)
            f,wr=n.receiver(p,q,A[a],B[b])
            out,wg=n.public_stage(gate,f)
            W.extend([n.offset(wr,r(1)),n.offset(wg,r(1))])
            ledger=[]
            for w in W:
                end=n.deficit(w,r(12),n.ZERO)
                ledger.append((energy(w),end))
            views.append(ledger)
        for l,h in zip(*views):
            # Terminal deficits of the inner reserve and outer feeder.
            # Restoring the first slot's common nonzero deficit adds the
            # same exp(-240) term to the two histories.
            a1=l[1]*n.exp(-120)+h[1]
            a2=h[1]*n.exp(-120)+l[1]
            b1=(l[0]+h[0])-a1
            b2=(h[0]+l[0])-a2
            # Scale the one-slot gap back to date 7 to avoid a vacuous
            # comparison of tiny unscaled numbers after long idle periods.
            worst=max(worst,abs(l[1]-h[1])*n.exp(50),abs(a1-a2),abs(b1-b2))
            maximum=max(maximum,l[0],h[0])
    need(worst<n.TOL and maximum<14,"native buffered alternative")
    print("PASS  64 calibrated four-cell devices with isolated external feeders")
    print("Maximum ledger error",n.mp.nstr(worst,6),"maximum single-slot work",n.mp.nstr(maximum,9))
    print("TX timing correction range",n.mp.nstr(min(tiny),8),n.mp.nstr(max(tiny),8))


def main(checkout):
    root=Path(checkout).resolve()/"learning-manufacture/key-between-two-lessons"
    for path,sig in HASHES.items():
        need(sha256((root/path).read_bytes()).hexdigest()==sig,"reference mismatch "+path)
    print("PASS  Seven reference files match PR 64 at 3edf6fd")
    # 'check' must be the upstream module, ahead of the local test driver.
    sys.path[:0]=[str(root/"without-issuer"),str(root/"private-sum")]
    import native
    import check as ref
    source_control(root/"first-difference/t4.tsv")
    test_fields(ref)
    model(native)


if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("usage: python reference.py /path/to/companion-repository")
    main(sys.argv[1])
