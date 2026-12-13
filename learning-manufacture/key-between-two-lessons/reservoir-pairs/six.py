"""Six-reader simulation. Every private word comes from accepted pairs.

The caller supplies simulated local source tapes. There is no key issuer and
no extra call to draw six local contribution words. Test code is variable
time and centralizes private fixtures for verification. No secret is printed.
"""
from functools import lru_cache, reduce
from itertools import combinations, product
from operator import xor
from random import Random
from typing import NamedTuple
import sys
from cells import table, decode, block_view, PHASES, need

READERS = range(6)
LINKS = tuple(combinations(READERS,2))
BLOCKS = 81920
FULL = (1<<BLOCKS)-1
SIZES = (176,160,176,48,48)
BYTES = sum(SIZES)
BITS = BYTES*8
ZERO = bytes(32)
FIELD = (1<<144) | 0x95


def add(*rows):
    n=len(rows[0])
    need(all(len(x)==n for x in rows),"word length")
    return reduce(xor,(int.from_bytes(v,"big") for v in rows)).to_bytes(n,"big")


def multiply(v,w,mod):
    answer=0
    top=1<<(mod.bit_length()-1)
    while w:
        if w&1:
            answer ^= v
        v <<= 1
        if v&top:
            v ^= mod
        w >>= 1
    return answer


M = tuple(bytes(multiply(x,y,0x11b) for y in range(256)) for x in range(256))


def column(x,n):
    v=1
    out=[]
    for _ in range(n):
        out.append(v)
        v=M[x][v]
    return bytes(out)


@lru_cache(maxsize=3)
def columns(n):
    return [column(x,n-16) for x in range(1,n+1)]


def linear(cols,v):
    # A translated column packs all field coordinates for a single XOR.
    result=0
    for col,a in zip(cols,v,strict=True):
        if a:
            result ^= int.from_bytes(col.translate(M[a]),"big")
    return result.to_bytes(len(cols[0]),"big")


@lru_cache(maxsize=2)
def inverse(n):
    # Invert the matrix of columns after the first 16 frozen bytes.
    size=n-16
    rows=[bytes(a)+bytes(int(i==j) for j in range(size))
          for i,a in enumerate(zip(*columns(n)[16:]))]
    for i in range(size):
        p=next(j for j in range(i,size) if rows[j][i])
        rows[i],rows[p]=rows[p],rows[i]
        rows[i]=rows[i].translate(M[M[rows[i][i]].index(1)])
        for j in range(size):
            if j != i and (v:=rows[j][i]):
                rows[j]=add(rows[j],rows[i].translate(M[v]))
    return tuple(bytes(c) for c in zip(*(row[size:] for row in rows)))


def lift(word):
    if not any(word):
        return bytes(16+len(word))
    return bytes(16)+linear(inverse(16+len(word)),word)


class Material(NamedTuple):
    row: bytes
    auth: bytes
    lab: bytes
    lower: bytes
    upper: bytes


def derive(raw):
    need(len(raw)==BYTES,"raw block")
    i=0
    words=[]
    for n in SIZES:
        words.append(linear(columns(n),raw[i:i+n]))
        i+=n
    return Material(*words)


def acquire_device(i,j):
    s=lambda k: 1 if k%2 else -1
    return table((s(i),s(j),s(i+j),s(i*j),s(i+j+1),s(j),s(i)))


def draw(rand):
    # Each draw makes BLOCKS simultaneous trial bits, packed by position.
    # Lower participant p=1/4, upper participant p=3/4. Both rounds independent.
    def local(high):
        bits=rand(BLOCKS)&rand(BLOCKS)
        return FULL^bits if high else bits
    return local(False),local(True),local(False),local(True)


def position_mask(bits,bit):
    return bits if bit else FULL^bits


def transcript(hw,tapes):
    mixes=[]
    portions=[]
    for a,b in (tapes[:2],tapes[2:]):
        z={}
        split=0
        for v in PHASES:
            mask=position_mask(a,v[0])&position_mask(b,v[1])
            z[v]=mask
            if decode(hw[v].public)==1:
                split |= mask
        mixes.append(split)
        portions.append(z)
    keep=mixes[0]&mixes[1]&(tapes[0]^tapes[2])
    need(keep == (mixes[0]&mixes[1]&(tapes[1]^tapes[3])),"shared keep mask")
    records={}
    # The key to each entry encodes four full pulses and four integrated
    # energy costs. The bitset gives every block index having this record.
    for u,v in product(PHASES,repeat=2):
        view=block_view(hw[u],hw[v])
        loc=portions[0][u]&portions[1][v]
        records[view]=records.get(view,0)|loc
    need(sum(w.bit_count() for w in records.values())==BLOCKS,"public classes")
    return keep,records


def selected(mask):
    ids=[]
    for j,w in enumerate(mask.to_bytes(BLOCKS//8,"little")):
        while w:
            t=w&-w
            ids.append((j,t))
            if len(ids)==BITS:
                return ids
            w ^= t
    raise RuntimeError("Insufficient mixed pairs. Abort without output.")


def read(tapes,positions):
    x=tapes[0].to_bytes(BLOCKS//8,"little")
    y=tapes[1].to_bytes(BLOCKS//8,"little")
    raw=bytearray(BYTES)
    for k,(i,flag) in enumerate(positions):
        a,b=bool(x[i]&flag),not bool(y[i]&flag)
        need(a==b,"reader mismatch")
        if a:
            raw[k//8] |= 128>>(k%8)
    return bytes(raw)


def swap(tapes,positions,delta):
    change=bytearray(BLOCKS//8)
    for k,(i,b) in enumerate(positions):
        if delta[k//8]&(128>>(k%8)):
            change[i]|=b
    mask=int.from_bytes(change,"little")
    # Only the two accepted orientations are ever touched. At these
    # positions exchanging the two complete rounds flips all four flags.
    return tuple(v^mask for v in tapes),mask.bit_count()


def qwords(material):
    return [add(*(v.lower if i==e[0] else v.upper for e,v in material.items() if i in e))
            for i in READERS]


def local_row(i,q):
    return b"".join(q.translate(M[3 if j==i else 2]) for j in range(1,6))


def local_lab(i,key):
    return b"".join(key if i in (0,j) else ZERO for j in range(1,6))


def mask(i,words,attr):
    return add(*(getattr(v,attr) for e,v in words.items() if i in e))


def recover(i,word,public):
    msg=add(*public)
    if i:
        return add(word,msg[32*(i-1):32*i]).translate(M[M[2].index(1)])
    return add(word,*(msg[j:j+32] for j in range(0,160,32))).translate(M[M[3].index(1)])


def tag(key,data):
    r=int.from_bytes(key[:18],"big")
    pad=int.from_bytes(key[18:],"big")
    z=0
    for i in range(0,len(data),18):
        x=int.from_bytes(data[i:i+18].ljust(18,b"\0"),"big")
        z=multiply(x^z,r,FIELD)
    return (pad^z).to_bytes(18,"big")


def tags(material,public):
    board=b"".join(public)
    out=[]
    for stage in range(2):
        for i,j in product(READERS,repeat=2):
            if i==j:
                continue
            key=material[tuple(sorted((i,j)))].auth
            k=36*(2*stage+int(i>j))
            out.append(tag(key[k:k+36],board if stage else public[i]))
    return tuple(out)


def agree(material):
    q=qwords(material)
    key=add(*q)
    rows=tuple(add(local_row(i,q[i]),mask(i,material,"row")) for i in READERS)
    values=[recover(i,q[i],rows) for i in READERS]
    need(all(k==key for k in values),"six-way agreement")
    lab=tuple(add(local_lab(i,values[i]),mask(i,material,"lab")) for i in READERS)
    need(add(*lab)==bytes(160),"diagnostic")
    return key,rows,lab


def experiment(rand):
    device,tapes,view,positions,material={},{},{},{},{}
    for e in LINKS:
        device[e]=acquire_device(*e)
        tapes[e]=draw(rand)
        view[e]=transcript(device[e],tapes[e])
        positions[e]=selected(view[e][0])
        material[e]=derive(read(tapes[e],positions[e]))
    return material,(device,tapes,view,positions)


def verify_lifts(material,aux):
    device,tapes,view,positions=aux
    key,board,lab=agree(material)
    q=qwords(material)
    auth=tags(material,board)
    leaves=(0,2,3,4,5)
    counts=[]
    # Only the five edges of one private star are needed. All other
    # edges may be fully disclosed, including their raw tapes.
    for bit in range(256):
        delta=(1<<bit).to_bytes(32,"big")
        delta_q=[delta.translate(M[3 if i==0 else 2]) for i in READERS]
        moved=0
        other=material.copy()
        for i in leaves:
            e=tuple(sorted((1,i)))
            u=delta_q[i]
            v=delta_q[1] if i==0 else ZERO
            by_end=(u,v) if i==0 else (v,u)
            changes=(local_row(i,u),bytes(144),local_lab(i,delta),*by_end)
            pieces=[lift(w) for w in changes]
            need(all(not any(s[:16]) for s in pieces),"frozen positions")
            new,flips=swap(tapes[e],positions[e],b"".join(pieces))
            moved+=flips
            need(transcript(device[e],new)==view[e],"chronological analog or refill record")
            other[e]=derive(read(new,positions[e]))
            need(other[e].auth==material[e].auth,"authentication materials")
        out,b,honest=agree(other)
        need(qwords(other)==[add(v,c) for v,c in zip(q,delta_q)],"contribution change")
        need(out==add(key,delta) and b==board and lab==honest,"full public record")
        # Tags are deterministic functions of the unchanged board and auth words.
        if bit in (0,127,255):
            need(tags(other,b)==auth,"tag replay")
        counts.append(moved)
    print("PASS  All 256 basis changes realized solely by whole-block reversals")
    print("Changed accepted blocks per alternative, min and max =",min(counts),max(counts))
    print("PASS  Ten links fixed in full, first 16 bytes fixed per block on five private links")
    print("PASS  All public pulse and refill records, keep masks, rows, tag inputs, diagnostics unchanged")
    print("PASS  60 directed tags recomputed on three alternatives and the original")


def run(fresh=False):
    if fresh:
        from secrets import randbits
        rand=randbits
    else:
        rand=Random(20261213).getrandbits
    material,aux=experiment(rand)
    counts=[v[0].bit_count() for v in aux[2].values()]
    key,board,lab=agree(material)
    need(len(key)==32 and len(tags(material,board))==60,"lengths")
    print("Source =", "fresh OS simulation" if fresh else "deterministic biased fixture")
    print("Blocks =",len(LINKS)*BLOCKS,"slots =",2*len(LINKS)*BLOCKS)
    print("Retained per link, min and max =",min(counts),max(counts),"needed =",BITS)
    print("PASS  Six readers, one 256-bit result, no extra contribution draws")
    print("PASS  60 tags and six masked comparisons. No result or digest exported.")
    # Negative control with all incident records of participant zero.
    known=add(*(material[0,j].lower for j in range(1,6)))
    need(recover(0,known,board)==key,"disclosed cut")
    print("CONTROL  Disclosing all five edges incident to one reader reveals the result")
    if not fresh:
        verify_lifts(material,aux)


if __name__=="__main__":
    if sys.argv[1:] not in ([],["--fresh"]):
        raise SystemExit("usage: python six.py [--fresh]")
    run(bool(sys.argv[1:]))
