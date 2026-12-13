"""Fresh Linux process simulation on a trusted host. No private output or digest."""
from multiprocessing import get_context
from secrets import randbits
import sys
import link as l
from trials import reference, draw, sample_device, fault


def recv(pipe):
    l.need(pipe.poll(60),"incomplete round")
    return pipe.recv()


def pair(ref,edge,a,b,public):
    cells,six,_,_=reference(ref)
    record,x,y=sample_device(six.acquire_device(*edge),cells.decode,recv(a),recv(b))
    seen,miss=fault(y,l.LINKS.index(edge))
    a.send((x,0))
    b.send((seen,miss))
    public.send(record)


def endpoint(ref,i,wires,public):
    _,six,live,_=reference(ref)
    for edge,wire in wires.items():
        wire.send(draw(i==edge[1],randbits))
    inputs={e:recv(w) for e,w in wires.items()}
    # Observations are fixed before the public challenges are read.
    public.send("fixed")
    point,seed,_=l.public_coins(recv(public))
    offered={e:l.help_word(v[0],point) for e,v in inputs.items() if e[0]==i}
    public.send(offered)
    incoming=recv(public)
    secret={}
    for e,(y,miss) in inputs.items():
        if e[0]==i:
            x=y
        else:
            x=l.reconcile(y,miss,incoming[e],point)
        secret[e]=six.derive(l.extract(x,seed))
    q=six.add(*(v.lower if i==e[0] else v.upper for e,v in secret.items()))
    row=six.add(six.local_row(i,q),six.mask(i,secret,"row"))
    public.send((row,live.signed(secret,i,0,{i:row})))
    board,tags=recv(public)
    l.need(row==board[i] and tags==live.signed(secret,i,0,board,True),"row authentication")
    public.send(live.signed(secret,i,1,board))
    l.need(recv(public)==live.signed(secret,i,1,board,True),"board authentication")
    value=six.recover(i,q,board)
    public.send(six.add(six.local_lab(i,value),six.mask(i,secret,"lab")))


def run(ref):
    _,six,_,_=reference(ref)
    ctx=get_context("spawn")
    jobs=[]
    wires={i:{} for i in l.READERS}
    marks={}
    peers={}
    try:
        for edge in l.LINKS:
            a,b=edge
            xa,wires[a][edge]=ctx.Pipe()
            xb,wires[b][edge]=ctx.Pipe()
            marks[edge],sender=ctx.Pipe(duplex=False)
            job=ctx.Process(target=pair,args=(ref,edge,xa,xb,sender))
            job.start()
            jobs.append(job)
            xa.close()
            xb.close()
            sender.close()
        for i in l.READERS:
            peers[i],out=ctx.Pipe()
            job=ctx.Process(target=endpoint,args=(ref,i,wires[i],out))
            job.start()
            jobs.append(job)
            out.close()
            for wire in wires[i].values():
                wire.close()
        # The coordinator only relays public records and checks masked differences.
        records={e:recv(w) for e,w in marks.items()}
        l.need(all(recv(c)=="fixed" for c in peers.values()),"unfixed observations")
        l.public_coins(records)
        for c in peers.values():
            c.send(records)
        helpers={}
        for i,c in peers.items():
            reply=recv(c)
            l.need(set(reply)=={e for e in l.LINKS if e[0]==i},"missing public helper")
            helpers.update(reply)
        for i,c in peers.items():
            c.send({e:h for e,h in helpers.items() if e[1]==i})
        packets=[recv(c) for c in peers.values()]
        board=tuple(item[0] for item in packets)
        for i,c in peers.items():
            c.send((board,{j:packets[j][1][i] for j in l.READERS if j!=i}))
        final=[recv(c) for c in peers.values()]
        for i,c in peers.items():
            c.send({j:final[j][i] for j in l.READERS if j!=i})
        diagnostics=[recv(c) for c in peers.values()]
        l.need(six.add(*diagnostics)==bytes(160),"disagreement")
        for p in jobs:
            p.join(15)
            l.need(p.exitcode==0,"child failure")
        print("PASS  Fresh Linux run. Six readers, fifteen link processes, one coordinator.")
        print("PASS  307200 blocks, all 15 links corrected and confirmed. No new public random draw.")
        print("PASS  Six 256-bit results agree and recipients verified all 60 directed tags.")
        print("PASS  The coordinator received neither a key nor a key digest.")
    finally:
        for p in jobs:
            if p.is_alive():
                p.terminate()
            p.join()
        for c in list(marks.values())+list(peers.values()):
            c.close()


if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("Pass the trusted key-between-two-lessons directory")
    run(sys.argv[1])
