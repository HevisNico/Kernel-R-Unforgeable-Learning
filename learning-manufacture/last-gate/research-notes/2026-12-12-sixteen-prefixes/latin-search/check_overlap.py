"""A four-control contradiction can move to a different set of four controls."""
from itertools import product
from latin_search import scan, separation, small_conflict


def build(n,d):
    if (d<1 or d&(d-1) or n&(n-1) or n<512*d):
        raise ValueError("use powers of two n,d with n>=512d")
    H=2*d
    A=[[(j^i, j%2 if i<H else 0, 0) for j in range(n)] for i in range(n)]
    shifts=[[H, 2*H, c*H, (3^c)*H] for c in (4,8)]
    for block,word in enumerate(product((0,1), repeat=4)):
        first=word[0]
        cur=start=block*32*d
        for pos,i in enumerate(shifts[first]):
            nxt=cur^i
            j=nxt if pos%2 else cur
            A[i][j]=(j^i,1-word[pos],int(pos == 3*first))
            cur=nxt
        assert cur==start
    return A,shifts


def projection(A,keys):
    solutions = []
    for bits in product((0,1), repeat=len(keys)):
        if scan(A,dict(zip(keys,bits)),{})[0] is None:
            solutions.append(bits)
    return solutions


def force_before_pinning(A):
    """Polynomial preliminary test. It can abstain on any unsupported case."""
    forced={}
    rounds=[]
    while True:
        trial={i:forced.get(i,int(sum(p for _,p,_ in row)*2>=len(A)))
               for i,row in enumerate(A)}
        walk,_,_ = scan(A,trial,{})
        if walk is None:
            return "SAT",rounds
        keys,closed = small_conflict(A,forced,{},trial,sorted(set(walk)-forced.keys()))
        rounds.append((keys,dict(forced)))
        if closed:
            return "UNSAT",rounds
        if len(keys) > len(A).bit_length()-1:
            return "ABSTAIN",rounds
        valid = [bits for bits in product((0,1),repeat=len(keys))
                 if scan(A,forced | dict(zip(keys,bits)),{})[0] is None]
        if not valid:
            return "UNSAT",rounds
        new={i:col[0] for i,col in zip(keys,zip(*valid)) if len(set(col))==1}
        if not new:
            return "ABSTAIN",rounds
        forced.update(new)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for n,d in ((512,1),(1024,2)):
        A,(R,S)=build(n,d)
        assert separation(A)==d
        a=R[0]
        left=projection(A,R)
        right=projection(A,S)
        assert {w[0] for w in left}=={1} and {w[0] for w in right}=={0}
        assert not projection(A,sorted(set(R+S)))
        trial={i:int(sum(p for _,p,_ in row)*2>=n) for i,row in enumerate(A)}
        walk,_,_=scan(A,trial,{})
        keys,closed=small_conflict(A,{}, {}, trial, sorted(set(walk)))
        assert keys==R and not closed
        failure,free,_=scan(A,{a:1},{})
        assert failure is None and len(free)==n+8
        assert sum(len(c)==1 for c in free)==16
        status,rounds=force_before_pinning(A)
        assert status=="UNSAT" and len(rounds)==2 and rounds[1][1][a]==1
        print("n=%d d=%d  first set forces 1, second forces 0, union has no solution" % (n,d))
        print("Single-screen pin depth >=%d  forced-control rounds=%d" % (n-24,len(rounds)))
        del A
    print("Overlap checks passed.")


if __name__=="__main__":
    main()
