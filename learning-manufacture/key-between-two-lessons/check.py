"""Reproducible, finite model checks. All test inputs are public simulations."""
from collections import Counter, defaultdict
from itertools import product, combinations, chain
from random import Random
from interval import supports, ordered, observe, select_pairs, bits_of, reader, attempt
from moments import M, INV, V, solve, derive, repair, public_helper, dot
from delayed import toeplitz,extract


def ring_tests():
    total=0
    for k in range(2,11):
        R,L = supports(k)
        lessons = R+L
        assert len(set(map(frozenset,lessons)))==4*k
        assert all(len(set(a))==3 for a in lessons)
        assert Counter(chain.from_iterable(lessons))==Counter({i:2 for i in range(6*k)})
        assert all(len(set(a)&set(b))<=1 for a,b in combinations(lessons,2))
        outputs=set()
        records=set()
        for x in product(range(2),repeat=k):
            actual = tuple(ordered(x))
            read,view = observe(actual,k,diagnostics=True)
            assert read==x
            assert tuple(int(actual[4*i+1]==L[2*i]) for i in range(k))==x
            assert all(w==(i%4 in (0,3)) for i,(_,w,_,_) in enumerate(view))
            assert all(v==(i%4 in (1,2)) for i,(_,_,v,_) in enumerate(view) if i)
            records.add(view)
            outputs.add(read)
            total+=1
        assert len(records)==1 and len(outputs)==2**k
    print("Ring sizes 2 through 10.",total,"orientations. One common observable record per size.")
    print("Negative control. The first attempted ID of each pair reveals all bits.")



def exposure_tests():
    k=8
    R,L=supports(k)
    signatures=defaultdict(set)
    snapshots=defaultdict(set)
    for x in product(range(2),repeat=k):
        state=set()
        writes=[None]*(6*k)
        for t,lesson in enumerate(ordered(x)):
            if t and attempt(state,lesson):
                for p in lesson:
                    assert writes[p] is None
                    writes[p]=t
            snapshots[t].add(tuple(sorted(state)))
        assert None not in writes
        for p,w in enumerate(writes):
            signatures[p].add(w)
            j,d=divmod(p,3)
            i=((j+d-1)%(2*k))//2
            assert w//4==i and w%4 in (1,2)
    assert all(len(s)==2 for s in signatures.values())
    assert all(len(v)==1+int(t%4==1) for t,v in snapshots.items())
    print("Exposure test at eight pairs. Each of 48 complete port traces takes two values.")
    print("All 32 snapshot times checked. Two states only at midpoints, one state otherwise.")

def unbiased_tests():
    # Weight a raw string by its number of ones plus a constant. This creates
    # dependence but is invariant under every independent within-pair swap.
    counts=defaultdict(Counter)
    for x in product(range(2),repeat=12):
        mask,w=select_pairs(x)
        counts[mask][w]+=1+sum(x)**2
    for mask,f in counts.items():
        assert len(f)==2**sum(mask) and len(set(f.values()))==1
    assert len(counts)==64
    # Fair one-bit marginals can coexist with complete repetition.
    kept={select_pairs((b,1-b)*6)[1] for b in range(2)}
    assert len(kept)==2
    print("4096 correlated raw inputs. Conditional uniformity in all 64 selection masks.")
    print("Negative control. A repeated fair choice gives just two six-bit outcomes.")


def tiny_privacy():
    # GF(4) = {0, 1, t, t+1}, t^2=t+1. Four raw symbols, one helper.
    mul=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
    def moment(raw,j):
        out=0
        for a,b in enumerate(raw):
            c=1
            for _ in range(j):
                c=mul[c][a]
            out^=mul[c][b]
        return out
    single=defaultdict(Counter)
    excess=defaultdict(Counter)
    adaptive=defaultdict(Counter)
    for x in product(range(4),repeat=4):
        h,k1,k2=[moment(x,j) for j in range(3)]
        for i in range(4):
            single[h,i,x[i]][k1,k2]+=1
        for i,j in combinations(range(4),2):
            excess[h,i,x[i],j,x[j]][k1,k2]+=1
        # The second index depends on the first observation. Only one key symbol here.
        i=h
        j=(i+1+(x[i]%3))%4
        adaptive[h,i,x[i],j,x[j]][k1]+=1
    assert all(len(f)==16 and set(f.values())=={1} for f in single.values())
    assert all(len(f)==4 and set(f.values())=={1} for f in adaptive.values())
    assert all(len(f)==4 for f in excess.values())
    print("GF(4) enumeration. 16 keys per allowed view, four after one excess symbol.")
    print("Adaptive two-observation version. All four single-symbol keys remain possible equally.")


def field_tests(rng):
    assert M[0x57][0x13]==0xfe
    assert all(M[i][INV[i]]==1 for i in range(1,256))
    for _ in range(12):
        raw=rng.randbytes(64)
        h,k=derive(raw)
        allowed=tuple(rng.sample(range(64),16))
        unseen=[i for i in range(64) if i not in allowed]
        A=[[row[i] for i in unseen] for row in V[64]]
        # Every target key has a completion given the leaked positions and helper.
        target=rng.randbytes(32)
        rhs=[b^dot([row[i] for i in allowed],[raw[i] for i in allowed])
             for row,b in zip(V[64],h+target)]
        completion=solve(A,rhs)
        assert completion is not None
        alt=bytearray(raw)
        for i,b in zip(unseen,completion):
            alt[i]=b
        assert derive(bytes(alt))==(h,target)
        assert all(alt[i]==raw[i] for i in allowed)
    print("Twelve full-size completion tests for arbitrary target keys with a fixed helper and 16 exposed bytes.")


def mixed_trials(rng):
    for n in (64,96):
        cases=0
        for e in range(17):
            for f in range((16-e)//2+1):
                raw=rng.randbytes(n)
                helper=public_helper(raw)
                noisy=list(raw)
                points=rng.sample(range(n),e+f)
                for i in points[:e]:
                    noisy[i]=None
                for i in points[e:]:
                    noisy[i]^=rng.randrange(1,256)
                assert repair(noisy,helper)==raw
                cases+=1
        assert cases==81
        assert reader(raw)==raw
        a,view=observe(ordered(bits_of(raw)),8*n,diagnostics=True)
        b,other=observe(ordered(bits_of(bytes(n))),8*n,diagnostics=True)
        assert a!=b and view==other
        bad=[None]*17+list(raw[17:])
        try:
            repair(bad,helper)
        except ValueError:
            pass
        else:
            raise AssertionError("excess erasures")
        # A wrong helper with 16 erasures produces a different accepted value.
        wrong=bytes([helper[0]^1])+helper[1:]
        alt=repair([None]*16+list(raw[16:]),wrong)
        assert alt!=raw and public_helper(alt)==wrong
        print(n,"bytes.",cases,"admissible erasure/error count pairs. Full-size traces compared.")
    print("Negative control. A modified helper can lead to incorrect agreement data.")


def hash_tests(rng):
    for n,m in ((4,3),(6,3),(5,4)):
        for x in range(1,1<<n):
            counts=Counter(toeplitz(x,n,m,s) for s in range(1<<(n+m-1)))
            assert len(counts)==1<<m and set(counts.values())=={1<<(n-1)}
    for _ in range(4):
        raw=rng.randbytes(96)
        z=int.from_bytes(raw,"little")
        seed=rng.getrandbits(1023)
        check=sum((sum(((z>>j)&1)*((seed>>(767+i-j))&1) for j in range(768))%2)<<i
                  for i in range(256))
        assert check==int.from_bytes(extract(raw,seed),"little")
    print("Toeplitz checks. 109 nonzero small differences across every seed, four full matrix comparisons.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    rng=Random(20261212)
    ring_tests()
    exposure_tests()
    unbiased_tests()
    tiny_privacy()
    field_tests(rng)
    mixed_trials(rng)
    hash_tests(rng)
    print("All model checks passed.")
