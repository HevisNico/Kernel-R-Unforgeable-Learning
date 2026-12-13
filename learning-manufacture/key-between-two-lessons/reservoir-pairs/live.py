"""Fresh Linux process simulation. Do not use the test result as a real key.

The coordinator gets only declared public records. Each link worker sees
one pair of tapes. The host can inspect processes. No secure erasure,
authentication of physical members or malicious host protection is claimed.
"""
from functools import reduce
from multiprocessing import get_context
from operator import or_
from secrets import randbits
import sys
from six import (BLOCKS, FULL, READERS, LINKS, BITS, acquire_device, transcript,
                 decode, selected, derive, add, mask, local_row, local_lab,
                 recover, tag, need)


def recv(conn):
    if not conn.poll(75):
        raise RuntimeError("Demo timed out without agreement")
    return conn.recv()


def tape(high):
    x=randbits(BLOCKS)&randbits(BLOCKS)
    return (FULL^x) if high else x


def pack_local(word,positions):
    x=word.to_bytes(BLOCKS//8,"little")
    y=bytearray(BITS//8)
    for k,(i,flag) in enumerate(positions):
        if x[i]&flag:
            y[k//8] |= 128>>(k%8)
    return bytes(y)


def worker(e,left,right,public,copies):
    hw=acquire_device(*e)
    for _ in range(copies):
        a0,a1=recv(left)
        b0,b1=recv(right)
        keep,records=transcript(hw,(a0,b0,a1,b1))
        # Every record denotes emitter pulses and four integrated energy costs.
        # No private tape, direction, key or digest is sent on the public channel.
        public.send((keep,records))


def signed(links,i,stage,data,checking=False):
    out={}
    for e,v in links.items():
        j=e[1] if i==e[0] else e[0]
        u,w=(j,i) if checking else (i,j)
        k=36*(2*stage+int(u>w))
        packet=data[u] if stage==0 else b"".join(data)
        out[j]=tag(v.auth[k:k+36],packet)
    return out


def reader(i,channels,public,copies):
    own={}
    for e,c in channels.items():
        high=i==e[1]
        own[e]=[]
        for _ in range(copies):
            pair=tape(high),tape(high)
            own[e].append(pair)
            c.send(pair)
    counts=recv(public)
    links={}
    for e,batches in own.items():
        raw=[]
        for (a,b),(keep,both) in zip(batches,counts[e],strict=True):
            need(keep==both&(a^b),"local acceptance flag")
            keybits=FULL^a if i==e[1] else a
            raw.append(pack_local(keybits,selected(keep)))
        links[e]=derive(add(*raw))
    q=add(*(v.lower if i==e[0] else v.upper for e,v in links.items()))
    row=add(local_row(i,q),mask(i,links,"row"))
    # Stage one signs only the sender's own row.
    public.send((row,signed(links,i,0,{i:row})))
    rows,received=recv(public)
    need(rows[i]==row and received==signed(links,i,0,rows,True),"first stage")
    public.send(signed(links,i,1,rows))
    need(recv(public)==signed(links,i,1,rows,True),"second stage")
    result=recover(i,q,rows)
    public.send(add(local_lab(i,result),mask(i,links,"lab")))


def run(copies):
    ctx=get_context("spawn")
    procs=[]
    endpoints=[{} for _ in READERS]
    links={}
    control={}
    try:
        for i,j in LINKS:
            e=i,j
            left,endpoints[i][e]=ctx.Pipe(duplex=False)
            right,endpoints[j][e]=ctx.Pipe(duplex=False)
            links[e],public=ctx.Pipe(duplex=False)
            p=ctx.Process(target=worker,args=(e,left,right,public,copies))
            p.start()
            procs.append(p)
            for handle in (left,right,public):
                handle.close()
        for i in READERS:
            control[i],public=ctx.Pipe()
            p=ctx.Process(target=reader,args=(i,endpoints[i],public,copies))
            p.start()
            procs.append(p)
            public.close()
            for handle in endpoints[i].values():
                handle.close()
        counts={}
        for e,c in links.items():
            counts[e]=[]
            for _ in range(copies):
                keep,view=recv(c)
                combined=reduce(or_,view.values(),0)
                need(combined==FULL and sum(x.bit_count() for x in view.values())==BLOCKS,
                     "missing or conflicting public profiles")
                both=reduce(or_,(loc for (u,v,cost),loc in view.items()
                                if decode(u)==decode(v)==1),0)
                need(keep&both==keep and keep.bit_count()>=BITS,"insufficient pairs")
                counts[e].append((keep,both))
        for i,c in control.items():
            c.send({e:counts[e] for e in LINKS if i in e})
        init=[recv(control[i]) for i in READERS]
        rows=tuple(v[0] for v in init)
        for i,c in control.items():
            c.send((rows,{j:init[j][1][i] for j in READERS if j!=i}))
        final=[recv(control[i]) for i in READERS]
        for i,c in control.items():
            c.send({j:final[j][i] for j in READERS if j!=i})
        comparisons=[recv(control[i]) for i in READERS]
        need(add(*comparisons)==bytes(160),"honest results disagree")
        for p in procs:
            p.join(15)
            need(p.exitcode==0,"child failure")
        print("Paired blocks =",len(LINKS)*BLOCKS*copies,"parity length =",copies)
        print("PASS  Six separate reader processes, 15 link workers, one public coordinator")
        print("PASS  Each reader used its own OS calls for biased tapes on five links")
        print("PASS  All 60 directed tags verified by recipients, six 256-bit results agree")
        print("PASS  No private key or key digest sent to the coordinator")
    finally:
        for p in procs:
            if p.is_alive():
                p.terminate()
            p.join()


if __name__=="__main__":
    if sys.argv[1:] not in ([],["--amplified"]):
        raise SystemExit("usage: python live.py [--amplified]")
    run(17 if sys.argv[1:] else 1)
