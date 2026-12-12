"""Each proper restriction of a prescribed control set extends, even with the outside."""
from itertools import product
from latin_search import scan, separation, small_conflict
from check_overlap import force_before_pinning, projection
from project import reject, joint_reject


def build(n,d,r):
    if (r<4 or r%2 or d<1 or d&(d-1) or n&(n-1)
            or n<d*(1<<(2*r+2))):
        raise ValueError("use powers of two n,d and n >= d*2**(2*r+2), r even >=4")
    H=2*d
    A=[[(j^i, j%2 if i<H else 0, 0) for j in range(n)] for i in range(n)]
    R=[H<<i for i in range(r-1)]
    R.append(sum(R))
    z=H<<(r-1)
    def cycle(block,shifts,word,odd):
        v=start=block*(H<<r)
        seen=set()
        for pos,i in enumerate(shifts):
            assert v//H not in seen
            seen.add(v//H)
            w=v^i
            j=v if pos%2==0 else w
            A[i][j]=(j^i,1-word[pos],int(pos==odd))
            v=w
        assert v==start
    cycle(0,R,[0]*r,0)
    block=0
    for word in product((0,1), repeat=r):
        if not any(word):
            continue
        for bit in (0,1):
            block+=1
            cycle(block,R[:2]+[z]+R[2:]+[z],word[:2]+(bit,)+word[2:]+(bit,),2)
    return A,R,z


def symbolic(r):
    # Quotient of each guard by an arbitrary active root shift. The guard
    # becomes a simple cycle after contracting the one edge of that shift.
    R=[1<<i for i in range(r-1)]
    R.append(sum(R))
    z=1<<(r-1)
    guard=R[:2]+[z]+R[2:]+[z]
    for a in R:
        v=0
        seen=set()
        for s in guard:
            if s==a:
                continue
            u=min(v,v^a)
            assert u not in seen
            seen.add(u)
            v^=s
        assert min(v,v^a)==0 and len(seen)==r+1


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for r in range(4,130,2):
        symbolic(r)
    print("Contracted cycle checks for 63 even root lengths from 4 through 128.")
    n,d,r=1024,1,4
    A,R,z=build(n,d,r)
    assert separation(A)==d
    trial={i:int(sum(p for _,p,_ in row)*2>=n) for i,row in enumerate(A)}
    walk,_,_ = scan(A,trial,{})
    keys,closed=small_conflict(A,{}, {}, trial, sorted(set(walk)))
    assert not closed and keys==R
    assert force_before_pinning(A)[0]=="ABSTAIN"
    assert not reject(A)
    audit = {}
    assert joint_reject(A,audit) and audit["last"]==z
    assert not projection(A,R+[z])
    assert (0,)*r not in projection(A,R)
    visits=0
    for a in R:
        # Keep the entire exterior at the *same* values in every restriction.
        candidate={i:int(i==a) for i in range(n)}
        assert scan(A,{i:candidate[i] for i in R},{})[0] is None
        for missing in R:
            partial={i:v for i,v in candidate.items() if i!=missing}
            assert scan(A,partial,{})[0] is None
            visits+=1
    conflict,free,_=scan(A,{R[0]:1},{})
    assert conflict is None and len(free)==n+15
    assert sum(len(c)==1 for c in free)==30
    print("n=1024, d=1. Each of four unit words works on the root alone.")
    print("One deletion with all other controls fixed:",visits,"of",visits,"feasible.")
    print("All 32 full choices on the root plus one outside control fail.")
    print("Pin depth in the screened search is at least",len(free)-60)
    print("Joint checks passed.")


if __name__=="__main__":
    main()
