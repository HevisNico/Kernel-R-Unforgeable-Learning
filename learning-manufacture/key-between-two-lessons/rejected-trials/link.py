"""One link of the complementary four-slot research experiment.

This is variable-time test code. Operations are on synthetic observations.
No keys are printed or stored. The public transcript must be delivered intact.
"""
from functools import reduce
from itertools import combinations
from operator import xor
from typing import NamedTuple

READERS = tuple(range(6))
LINKS = tuple(combinations(READERS, 2))
BLOCKS = 20480
N = 6400
M = 4864
DEG = 208
FIELD_BITS = 144
SEED = N - 1
PUBLIC = FIELD_BITS + SEED
WMIN = 2638
FULL = (1 << BLOCKS) - 1
WORD = (1 << N) - 1
TAG = (1 << FIELD_BITS) - 1
F144 = (1 << FIELD_BITS) | 0x95


class Abort(Exception):
    """Stop the run without a result."""


def need(ok, reason):
    if not ok:
        raise Abort(reason)


def positions(word):
    while word:
        x = word & -word
        yield x.bit_length() - 1
        word ^= x


def take(samples, mask, n=N):
    """Time index zero in the low bit. Use the first n accepted positions."""
    need(0 <= mask <= FULL and 0 <= samples <= FULL, "invalid samples")
    need(mask.bit_count() >= n, "too few private contacts")
    # Read packed bytes to avoid rescanning long words for every contact.
    data = samples.to_bytes(BLOCKS//8,"little")
    out = bytearray((n+7)//8)
    j = 0
    for i,x in enumerate(mask.to_bytes(BLOCKS//8,"little")):
        while x:
            bit = x & -x
            if data[i] & bit:
                out[j//8] |= 1 << (j%8)
            j += 1
            if j == n:
                return int.from_bytes(out,"little")
            x ^= bit
    raise Abort("insufficient samples")


def screen(x,n):
    # A fail-stop control for stuck or repeating streams, not an entropy test.
    need(0<=x<1<<n and n>64,"invalid stream")
    for d in range(1,65):
        need((x ^ (x>>d)) & ((1<<(n-d))-1),"short period")


def public_coins(records):
    """A record is (sum-1 mask, sum-2 mask) for the first of four slots.

    Pair consecutive rejections within each link. A 0 followed by a 2 gives
    a zero. A 2 followed by a 0 gives a one. Equal sums and odd tails drop.
    """
    need(set(records)==set(LINKS), "missing public records")
    buf = bytearray((PUBLIC+7)//8)
    count = 0
    for edge in LINKS:
        keep,two = records[edge]
        need(0 <= keep <= FULL and 0 <= two <= FULL and not keep & two, "invalid sums")
        need(keep.bit_count() >= N, "too few private contacts")
        label = take(two,FULL^keep,(FULL^keep).bit_count()) if keep!=FULL else 0
        for i in range(0,(FULL^keep).bit_count()-1,2):
            pair=(label>>i)&3
            if pair==1 or pair==2:
                if count<PUBLIC and pair==1:
                    buf[count//8] |= 1 << (count%8)
                count+=1
    need(count>=PUBLIC, "too few public coins")
    bits=int.from_bytes(buf,"little")
    screen(bits,PUBLIC)
    return bits & TAG, bits >> FIELD_BITS, count


def gf_mul(a,b,k=FIELD_BITS,poly=F144):
    z=0
    while b:
        if b&1:
            z ^= a
        b >>= 1
        a <<= 1
        if a >> k:
            a ^= poly
    return z


def fingerprint(x,point):
    """Fixed 45 field words. At most degree 44 in the public challenge."""
    z=0
    for i in reversed(range(0,N,FIELD_BITS)):
        z=gf_mul(z,point) ^ ((x>>i)&TAG)
    return z


def toeplitz(x,seed,n,m):
    need(0<=x<1<<n and 0<=seed<1<<(n+m-1), "Toeplitz dimensions")
    flip=int(format(x,"0%db"%n)[::-1],2)
    dst=bytearray((m+7)//8)
    for i in range(m):
        dst[i//8] |= (((seed>>i)&flip).bit_count()&1) << (i%8)
    return int.from_bytes(dst,"little")


# Binary BCH polynomial from the one-batch construction. Its 32 consecutive
# zeros provide the correction syndromes, independent of the public seed.
G=0x1cbbe3f0dbec563b5fb20ff07f7aa45ff026fb378a601cdd0fdd1
ORDER=8191


def field():
    exp,log=[],[None]*(ORDER+1)
    v=1
    for j in range(ORDER):
        need(log[v] is None,"field period")
        exp.append(v)
        log[v]=j
        v <<= 1
        if v>ORDER:
            v ^= 0x201b
    need(v==1,"field generator")
    return exp*2,log


E,LOG=field()


def mul(x,y):
    return E[LOG[x]+LOG[y]] if x and y else 0


def inv(x):
    need(x!=0,"zero pivot")
    return E[ORDER-LOG[x]]


def xor_all(seq):
    return reduce(xor,seq,0)


def rem(x,g=G):
    size=g.bit_length()
    while x.bit_length()>=size:
        x ^= g << (x.bit_length()-size)
    return x


def evaluations(r):
    ones=list(positions(r))
    return [xor_all(E[(i*j)%ORDER] for i in ones) for j in range(1,33)]


def recurrence(sequence):
    """Berlekamp–Massey. Coefficients in ascending powers with constant 1."""
    size=len(sequence)
    c=[1]+[0]*size
    b=c.copy()
    L,age,pivot=0,1,1
    for n,s in enumerate(sequence):
        delta=s ^ xor_all(mul(c[j],sequence[n-j]) for j in range(1,L+1))
        if not delta:
            age+=1
            continue
        saved=c.copy()
        q=mul(delta,inv(pivot))
        for j in range(size+1-age):
            c[j+age] ^= mul(q,b[j])
        if 2*L<=n:
            L,b,pivot,age=n+1-L,saved,delta,1
        else:
            age+=1
    need(2*L<=size, "locator degree")
    return c[:L+1]


def eval_at(p,a):
    z=0
    for c in reversed(p):
        z=mul(z,a)^c
    return z


def erased_values(where,syn):
    size=len(where)
    a=[[E[(j*i)%ORDER] for i in where]+[syn[j-1]] for j in range(1,size+1)]
    for i in range(size):
        k=next((k for k in range(i,size) if a[k][i]),None)
        need(k is not None, "erasure rank")
        a[i],a[k]=a[k],a[i]
        u=inv(a[i][i])
        a[i]=[mul(u,x) for x in a[i]]
        for k in range(size):
            if k!=i and a[k][i]:
                r=a[k][i]
                a[k]=[x^mul(r,y) for x,y in zip(a[k],a[i])]
    out=[row[-1] for row in a]
    need(all(x in (0,1) for x in out), "nonbinary erasures")
    return sum(x << i for x,i in zip(out,where))


def correct(y,missing,h):
    """Recover the reference when erasures plus twice the number of errors is at most 32."""
    need(0<=y<=WORD and 0<=missing<=WORD and 0<=h<1<<DEG,"reconciliation dimensions")
    need(missing.bit_count()<=32,"too many erasures")
    where=list(positions(missing))
    y &= WORD^missing
    syn=evaluations(h^rem(y))
    # Each difference S[j+1]+alpha^i S[j] removes one known location.
    for i in where:
        syn=[a^mul(E[i],b) for a,b in zip(syn[1:],syn)]
    C=recurrence(syn)
    if len(C)>1:
        roots=[i for i in range(N) if not eval_at(C,E[ORDER-i])]
        need(len(roots)==len(C)-1, "locator outside block")
        for i in roots:
            need(not (missing>>i)&1, "overlapping error")
            y ^= 1 << i
    if where:
        y |= erased_values(where,evaluations(h^rem(y)))
    need(rem(y)==h,"inconsistent correction")
    return y


class Help(NamedTuple):
    weight: int
    residue: int
    check: int


def help_word(x,point):
    need(0<=x<=WORD and 0<=point<=TAG,"input size")
    w=x.bit_count()
    need(WMIN<=w<=N-WMIN,"weight outside entropy budget")
    screen(x,N)
    return Help(w,rem(x),fingerprint(x,point))


def reconcile(y,missing,msg,point):
    need(0<=point<=TAG and WMIN<=msg.weight<=N-WMIN, "invalid public data")
    x=correct(y,missing,msg.residue)
    need(x.bit_count()==msg.weight,"weight mismatch")
    screen(x,N)
    need(fingerprint(x,point)==msg.check,"confirmation failed")
    return x


def systematic(x,seed,n=N,m=M):
    need(0<m<n and 0<=x<1<<n, "systematic dimensions")
    return (x & ((1<<m)-1)) ^ toeplitz(x>>m,seed,n-m,m)


def extract(x,seed):
    return systematic(x,seed).to_bytes(M//8,"little")
