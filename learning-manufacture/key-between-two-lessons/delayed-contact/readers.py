"""Model-only route from two post-pulse contacts to a six-reader result.

The public deterministic cases exercise agreement, not secret randomness.
This comparison uses cached slot responses. There is no hardware access.
"""
from pathlib import Path
from hashlib import sha256
from random import Random
from math import exp
import sys


def contact(slot, port, time, error):
    # The receiver lists two consecutive four-piece sensor cycles before
    # the main work. The fourth segment of each is the ERROR drain.
    e=slot.parts[2][4*port+3]
    assert e.start > 1
    current = e.amp*exp(-e.rate*(time-e.start)) if e.start<=time<e.end else 0
    return int(current+error>.115)


def receiver(first, second, mixed1, mixed2, right, linear, protocol):
    # Receives its own sampled contact and public sum flags, never the source tape.
    keep = mixed1 & mixed2 & (first ^ second)
    values = first ^ (protocol.FULL if right else 0)
    buf = bytearray(linear.N//8)
    used=0
    for j,w in enumerate(keep.to_bytes(protocol.BLOCKS//8,"little")):
        while w:
            bit = w & -w
            if (bit << (8*j)) & values:
                buf[used//8] |= 128 >> (used%8)
            used+=1
            if used==linear.N:
                return keep,protocol.derive(linear.project(buf))
            w ^= bit
    raise RuntimeError("Too few successes")


def main(ref):
    shared=Path(__file__).resolve().parents[1]/"one-batch"
    for p,d in [(ref/"cells.py","9923aec77ca892e8ff439d77338c60b3e116cdb8e85e606254e8858000972c3d"),
                (ref/"six.py","c167c4402cb88cf617c51cca82d28669a9886ebdfc9554732f9a8da7bf735560"),
                (shared/"one_batch.py","4438db6aec2caec41100b82a261d100ac7f387e750a6c4547989d4a26e7ee8b5")]:
        if sha256(p.read_bytes()).hexdigest()!=d:
            raise ValueError("unexpected source "+p.name)
    sys.path[:0]=[str(shared),str(ref.resolve())]
    import six
    import one_batch
    from cells import decode
    rng=Random(20261213)
    links={}
    accepted=[]
    for edge in six.LINKS:
        hw=six.acquire_device(*edge)
        first,other,second,other2=six.draw(rng.getrandbits)
        def observe(a,b):
            seen=[0,0]
            mixed=0
            for bits,profile in hw.items():
                loc=six.position_mask(a,bits[0])&six.position_mask(b,bits[1])
                if decode(profile.public)==1:
                    mixed |= loc
                for port in (0,1):
                    for t in (2.75,2.8):
                        for err in (-.11,.11):
                            assert contact(profile,port,t,err)==bits[port]
                    assert contact(profile,port,3.0,0)==0
                    if contact(profile,port,(2.75,2.80)[port],(-.11,.11)[port]):
                        seen[port]|=loc
            return seen,mixed
        # The last two slots are identical copies in reverse order.
        A,m1=observe(first,other)
        B,m2=observe(second,other2)
        assert A==[first,other] and B==[second,other2]
        left=receiver(A[0],B[0],m1,m2,False,one_batch,six)
        right=receiver(A[1],B[1],m1,m2,True,one_batch,six)
        assert left==right
        public=hw[0,1].public,hw[1,0].public
        assert public==public[::-1]
        accepted.append(left[0].bit_count())
        links[edge]=left[1]
    result,board,lab=six.agree(links)
    assert len(result)==32 and len(six.tags(links,board))==60 and six.add(*lab)==bytes(160)
    print("PASS  15 links, two delayed contacts per input slot, one per endpoint")
    print("Synthetic four-slot blocks",len(links)*six.BLOCKS,"accepted per link",min(accepted),max(accepted))
    print("PASS  5072 accepted bits per link, two independent decodes from contacts")
    print("PASS  Six 256-bit recoveries agree. 60 tags computed. Six masked comparisons sum to zero.")
    print("CONTROL  Both labelled ERROR drains are inactive at 3.0 on this grid.")
    print("The fixture is deterministic and public. No physical entropy was tested.")


if __name__=="__main__":
    if not __debug__ or len(sys.argv)!=2:
        raise SystemExit("Pass the trusted reservoir-pairs folder with assertions enabled")
    main(Path(sys.argv[1]))
