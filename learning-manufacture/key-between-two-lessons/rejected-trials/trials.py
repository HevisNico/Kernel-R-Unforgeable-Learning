"""Publicly reproducible trials and a reader for a pinned, trusted PR 64 checkout."""
from hashlib import sha256
from pathlib import Path
from random import Random
import sys
import link as l


def reference(folder):
    base=Path(folder).resolve()
    for path,digest in (
        ("delayed.py","e98e045f4919bdb33745941dd03ff135f427a9a47c995ed1277005f27ac54a0c"),
        ("reservoir-pairs/cells.py","9923aec77ca892e8ff439d77338c60b3e116cdb8e85e606254e8858000972c3d"),
        ("reservoir-pairs/six.py","c167c4402cb88cf617c51cca82d28669a9886ebdfc9554732f9a8da7bf735560"),
        ("reservoir-pairs/live.py","915d5690f548a767d2db01e32812c04a443a0ddfc08fca4df074abe86019e14c")):
        l.need(sha256((base/path).read_bytes()).hexdigest()==digest,"reference mismatch "+path)
    sys.path[:0]=[str(base/"reservoir-pairs"),str(base)]
    import cells, six, live, delayed
    return cells,six,live,delayed


def draw(high,rand):
    tape=rand(l.BLOCKS)&rand(l.BLOCKS)
    return tape^l.FULL if high else tape


def fault(y,n):
    # All links at the correction boundary, from 16 errors to a mixture
    # of 2 errors and 28 marked losses. Locations fixed before confirmation.
    rng=Random(1700+n)
    pts=rng.sample(range(l.N),16+n)
    erased=sum(1<<j for j in pts[:2*n])
    flips=sum(1<<j for j in pts[2*n:])
    return (y^flips)&(l.WORD^erased),erased


def sample_device(hw,decode,low,high):
    """The upper endpoint pre-complements its private choice on a fixed schedule."""
    A,B=low,high^l.FULL
    keep=two=0
    observed=[0,0]
    for (a,b),profile in hw.items():
        region=(A if a else A^l.FULL)&(B if b else B^l.FULL)
        sequence=[profile,hw[1-a,1-b],hw[1-a,1-b],profile]
        sums=[decode(slot.public) for slot in sequence]
        l.need(sums==[a+b,2-a-b,2-a-b,a+b],"four-slot decoding")
        if sums[0]==1:
            keep|=region
        elif sums[0]==2:
            two|=region
        for p,(t,eps) in enumerate(((2.75,-.11),(2.80,.11))):
            from math import exp
            reads=[]
            for slot in sequence:
                seg=slot.parts[2][4*p+3]
                raw=seg.amp*exp(-seg.rate*(t-seg.start)) if seg.start<=t<seg.end else 0
                reads.append(int(raw+eps>.115))
            l.need(reads==[reads[0],1-reads[0],1-reads[0],reads[0]],"uncertain replay")
            if reads[0]:
                observed[p]|=region
    l.need(keep==A^B and two==A&B,"sum records")
    left=l.take(observed[0],keep)
    right=l.take(l.FULL^observed[1],keep)
    return (keep,two), left, right


def fixture(ref=None):
    rng=Random(12582026).getrandbits
    records,words={},{}
    if ref:
        cells,six,_,delayed=reference(ref)
    for n,e in enumerate(l.LINKS):
        a,b=draw(False,rng),draw(True,rng)
        keep,two=l.FULL^a^b,a&(l.FULL^b)
        x,y=l.take(a,keep),l.take(b,keep)
        if ref:
            sums,lhs,rhs=sample_device(six.acquire_device(*e),cells.decode,a,b)
            l.need((sums,lhs,rhs)==((keep,two),x,y),"delayed contact mismatch")
        records[e]=keep,two
        words[e]=x,*fault(y,n)
    point,seed,coins=l.public_coins(records)
    weights=[]
    material={}
    for e,(x,y,missing) in words.items():
        msg=l.help_word(x,point)
        weights.append(msg.weight)
        z=l.reconcile(y,missing,msg,point)
        l.need(z==x and l.extract(x,seed)==l.extract(z,seed),"decoder output")
        if ref:
            raw=l.extract(x,seed)
            expected=(x&((1<<l.M)-1))^delayed.toeplitz(x>>l.M,l.N-l.M,l.M,seed)
            l.need(expected==int.from_bytes(raw,"little"),"original Toeplitz")
            material[e]=six.derive(raw)
    accepted=[v[0].bit_count() for v in records.values()]
    print("PASS  Deterministic public fixture, 15 links,",l.BLOCKS,"four-slot blocks each")
    print("Accepted min and max",min(accepted),max(accepted),"required",l.N)
    print("Public coins from rejected orders",coins,"used",l.PUBLIC)
    print("Raw Hamming weights from",min(weights),"to",max(weights))
    print("PASS  15 boundary fault patterns corrected, confirmed and reduced to 608 bytes on each link")
    if ref:
        result,rows,diag=six.agree(material)
        l.need(len(result)==32 and len(six.tags(material,rows))==60,"PR 64 shape")
        l.need(six.add(*diag)==bytes(160),"diagnostic sum")
        print("PASS  Pinned contact profiles, all four slot sums, original Toeplitz and exact agreement of six readers")
        print("PASS  60 directed tags computed and six masked comparisons sum to zero")


if __name__=="__main__":
    if len(sys.argv)>2:
        raise SystemExit("Pass the trusted key-between-two-lessons directory or no argument")
    fixture(*sys.argv[1:])
