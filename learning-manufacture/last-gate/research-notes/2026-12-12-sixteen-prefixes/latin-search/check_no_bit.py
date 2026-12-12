"""One local conflict, no forced coordinate there, four hidden restrictions."""
from itertools import product
from project import reject
from latin_search import scan, separation, small_conflict
from check_overlap import force_before_pinning, projection


def build(n,d):
    if (d<1 or d&(d-1) or n&(n-1) or n<512*d):
        raise ValueError("use powers of two n,d with n>=512d")
    H=2*d
    A=[[(j^i, j%2 if i<H else 0, 0) for j in range(n)] for i in range(n)]
    root=[1,2,4,7]
    used=set()
    def cycle(start,shifts,word,odd):
        v=start
        for pos,i in enumerate(shifts):
            assert v not in used
            used.add(v)
            w=v^i
            y=(v if pos%2==0 else w)*H
            A[i*H][y]=(y^(i*H),1-word[pos],int(pos==odd))
            v=w
        assert v==start
    cycle(0,root,[0]*4,0)
    extras=[]
    for index,j in enumerate(root):
        s=[j,3,8,j^3^8]
        extras.append([H*i for i in s])
        span={0,j,3,j^3,8,j^8,3^8,j^3^8}
        v=next(i for i in range(16) if i not in span)
        offsets=[0,j^8,v,v^j^8]
        for k,tail in enumerate(product((0,1),repeat=3)):
            start=16*(1+2*index+k//4)+offsets[k%4]
            cycle(start,s,(1,*tail),2)
    assert len(used)==132
    return A,[H*i for i in root],extras


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for n,d in ((512,1),(1024,2)):
        A,R,extra=build(n,d)
        assert separation(A)==d
        trial={i:int(sum(p for _,p,_ in row)*2>=n) for i,row in enumerate(A)}
        walk,_,_ = scan(A,trial,{})
        keys,closed = small_conflict(A,{}, {}, trial, sorted(set(walk)))
        assert keys==R and not closed
        root=projection(A,R)
        assert (0,0,0,0) not in root
        assert all(w in root for w in product((0,1),repeat=4) if sum(w)==1)
        assert all({w[0] for w in projection(A,S)}=={0} for S in extra)
        assert force_before_pinning(A)[0]=="ABSTAIN"
        fail,free,_=scan(A,{R[0]:1},{})
        assert fail is None and len(free)==n+1
        assert sum(len(c)==1 for c in free)==2
        print("n=%d d=%d  first projection size=%d, all four unit words present" % (n,d,len(root)))
        print("Extra projections force four zeros. Initial pin depth >=%d." % (n-3))
        log = {}
        assert reject(A,log) and set(log["root"])==set(R)
        assert len(log["outside"])==6
        print("Independent tests rejected all four flips with six exterior controls.")
        del A
    print("No-bit checks passed.")


if __name__=="__main__":
    main()
