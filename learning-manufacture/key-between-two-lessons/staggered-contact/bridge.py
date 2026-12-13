"""A research fixture using the pinned PR 64 checkout. No keys are logged."""
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import exp, fsum
from pathlib import Path
from random import Random
from secrets import randbits
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")


@lru_cache(None)
def prepare(base):
    global l, t, g, old, processes, cells, six, live
    path = Path(base).resolve()
    for name, digest in (
        ("rejected-trials/link.py","cfbb80332c4e060069ea36f5874eb470eec8481e030dba4dff511ab790d6b4ee"),
        ("rejected-trials/trials.py","39290fd5139a484ebcf88a25325975ba2c79fd8f1e8fa1f0120081f3e39e6fab"),
        ("rejected-trials/processes.py","b11c8b7372b67afe263ce44ec37b27c7d1730c6e198a7f0cdd1f55cc71a30339"),
        ("rejection-order/guards.py","87cfe5876bee7133b375e44f4062ce240a2f024a53f04995df464db8dce2f1c1"),
        ("rejection-order/replay.py","3327ddee0a2cb4e536f927d6f5938073b8acdb59f6418efb7eb746f123e429bc")):
        if sha256((path/name).read_bytes()).hexdigest() != digest:
            raise RuntimeError("Reference mismatch in "+name)
    sys.path[:0] = [str(path/"rejected-trials"), str(path/"rejection-order")]
    import link as l, trials as t, guards as g, replay as old, processes
    cells, six, live, _ = t.reference(path)


def profiles(device):
    # A distinct timing corner on each slot. All choices fixed before the bits.
    out = {}
    for j in range(4):
        p, q = (j & 1), (j >> 1)
        def route(x):
            return .01+.02*x
        def skew(x):
            return .005 if x else -.005
        for a,b in cells.PHASES:
            out[j,a,b] = cells.slot((a,b), device, (route(p),route(q)),
                                    (route(q), .66+.02*p, 1.44+.001*(2*q-1), 3.9+.001*(2*p-1)),
                                    (.74,1.14), (skew(1-q),skew(1-p)))
        assert out[j,0,1].public == out[j,1,0].public
        for a,b in cells.PHASES:
            row = out[j,a,b]
            for d,e in product((-.004,.024), repeat=2):
                assert cells.decode((row.public[0]+d, row.public[1]+e)) == a+b
    return out


def scenario(hw, a, b):
    # a,b are the two choices before complementing the second command.
    c = a,1-b
    d = 1-a,b
    return [hw[(j,)+cd] for j,cd in enumerate((c,d,d,c))]


def contact(row, port, time):
    piece = row.parts[2][4*port+3]
    return (piece.amp*exp(-piece.rate*(time-piece.start))
            if piece.start <= time < piece.end else 0.)


def observe(hw, lo, hi):
    # Each 2048-block interval gives a 16-bit charge reading per cell.
    # This meter observes native inner pumps directly, without a feeder.
    count = l.BLOCKS//2048
    groups = []
    keep = two = left = right = 0
    for a,b in cells.PHASES:
        trace = scenario(hw,a,b)
        sums = [cells.decode(p.public) for p in trace]
        assert sums == [1+a-b,1-a+b,1-a+b,1+a-b]
        region = (lo if a else lo^l.FULL) & (hi if b else hi^l.FULL)
        if sums[0] == 1:
            keep |= region
            for port, expected in enumerate((a,1-b)):
                for time,error in product((2.76,2.80),(-.11,.11)):
                    assert (contact(trace[0],port,time)+error>.115) == expected
            if contact(trace[0],0,2.76)+.11 > .115:
                left |= region
            if contact(trace[0],1,2.80)-.11 <= .115:
                right |= region
        if sums[0] == 2:
            two |= region
        totals = tuple(fsum(slot.costs[i] for slot in trace) for i in range(4))
        groups.append((region,totals))
    assert keep == l.FULL^lo^hi and two == lo & (l.FULL^hi)
    x,y = l.take(left,keep), l.take(right,keep)
    assert x == y == l.take(lo,keep) == l.take(hi,keep)
    data = []
    for j in range(count):
        bits = ((1<<2048)-1) << (j*2048)
        for i,bound in enumerate((4.8,4.8,7.,14.)):
            total = fsum((r & bits).bit_count()*v[i] for r,v in groups)
            # Use work as the numerical proxy for integrated native pump
            # charge. Endpoint error below 2^-71 does not affect the alphabet.
            val = total*(65536/(2048*4*bound))
            data.append(min(65535,max(0,int(val))))
    assert len(data)*16 == 640
    return ((keep,two),tuple(data)),x,y


def select(public):
    """Build the seed for edge e only from the public sums on other edges."""
    l.need(set(public) == set(l.LINKS), "missing links")
    codes = {}
    for e in l.LINKS:
        record, meter = public[e]
        l.need(record[0].bit_count() >= l.N, "too few private contacts")
        l.need(len(meter)==40 and all(0<=v<65536 for v in meter),"invalid meter")
        codes[e] = g.encode({e:record},l.BLOCKS)
    out = {}
    for edge in l.LINKS:
        value, total = 0,1
        for other in l.LINKS:
            if other != edge:
                code = codes[other]
                value += total*code.value
                total *= code.total
        try:
            s,_ = g.Encoding((),value,total,0).split(l.PUBLIC)
        except g.ShortSample as exc:
            raise l.Abort(str(exc)) from exc
        l.screen(s,l.PUBLIC)
        out[edge] = s & l.TAG, s >> l.FIELD_BITS, total.bit_length()-1
    return out


def skew(edge):
    i,j = edge
    return tuple(1 if v%2 else -1 for v in (i,j,i+j,i*j,i+j+1,j,i))


def exercise(base):
    prepare(base)
    public,words = {},{}
    rnd = Random(12582026).getrandbits
    for edge in l.LINKS:
        a,b = old.asymmetric(False,rnd), old.asymmetric(True,rnd)
        record,x,y = observe(profiles(skew(edge)),a,b)
        public[edge] = record
        words[edge] = x,y,l.take(a,record[0][0]),l.take(b,record[0][0])
    vals = select(public)
    cap = [v[2] for v in vals.values()]
    print("PASS 15 hybrid links, 307200 blocks, 40 sixteen-bit meter outputs per link")
    print("Fourteen-link floor(log2 T) range",min(cap),max(cap),"threshold 6703")
    result, local = {},{}
    for n,e in enumerate(l.LINKS):
        u,d,_ = vals[e]
        x,y,a,b = words[e]
        faulty,missing = t.fault(y,n)
        z = l.reconcile(faulty,missing,l.help_word(x,u),u)
        assert z == x
        result[e] = six.derive(l.extract(z,d))
        assert a == b and l.extract(a,d) == l.extract(b,d)
        local[e] = six.derive(l.extract(a,d))
        # Directly re-encode all other links instead of using mixed products.
        others = {f:v[0] for f,v in public.items() if f!=e}
        bits,_ = g.encode(others).split()
        assert bits == (d << l.FIELD_BITS) | u
    key,board,diag = six.agree(result)
    assert local == result and six.agree(local)[0] == key
    assert len(six.tags(result,board)) == 60 and six.add(*diag) == bytes(160)
    print("PASS Independent recomputation of 15 seeds, 15 boundary corrections, six agree")
    print("PASS Local choice replay matches delayed reads, 60 directed tags computed")


def worker(base,edge,a,b,channel):
    prepare(base)
    record,x,y = observe(profiles(skew(edge)),processes.recv(a),processes.recv(b))
    a.send((x,0))
    b.send(t.fault(y,l.LINKS.index(edge)))
    channel.send(record)


def endpoint(base,who,wires,channel):
    prepare(base)
    for e,w in wires.items():
        w.send(old.asymmetric(who==e[1],randbits))
    inputs = {e:processes.recv(w) for e,w in wires.items()}
    channel.send("fixed")
    params = select(processes.recv(channel))
    channel.send({e:l.help_word(v[0],params[e][0]) for e,v in inputs.items() if e[0]==who})
    helpers = processes.recv(channel)
    links = {}
    contributions = []
    for e,(reading,erased) in inputs.items():
        point,seed,_ = params[e]
        lower = who==e[0]
        if not lower:
            reading = l.reconcile(reading,erased,helpers[e],point)
        material = six.derive(l.extract(reading,seed))
        links[e] = material
        contributions.append(material.lower if lower else material.upper)
    q = six.add(*contributions)
    row = six.add(six.local_row(who,q),six.mask(who,links,"row"))
    channel.send((row,live.signed(links,who,0,{who:row})))
    board,tags = processes.recv(channel)
    l.need(row==board[who] and tags==live.signed(links,who,0,board,True),"row check")
    channel.send(live.signed(links,who,1,board))
    l.need(processes.recv(channel)==live.signed(links,who,1,board,True),"board check")
    recovered = six.recover(who,q,board)
    channel.send(six.add(six.local_lab(who,recovered),six.mask(who,links,"lab")))


def fresh(base):
    prepare(base)
    # Reuse the reference relay only. Child targets are defined in this file.
    processes.pair = worker
    processes.endpoint = endpoint
    l.public_coins = select
    processes.run(str(Path(base).resolve()))


if __name__ == "__main__":
    if len(sys.argv)==2:
        exercise(sys.argv[1])
    elif len(sys.argv)==3 and sys.argv[2]=="--fresh":
        fresh(sys.argv[1])
    else:
        raise SystemExit("Pass key-between-two-lessons and optionally --fresh")
