"""Large XOR array, audited by its disjoint blocks. No dense materialization."""
from itertools import product
from latin_search import scan


def build_block(word):
    # All indices here are relative to one block of 128 names on each side.
    # This is d=1, with H={0,1}. Use global control IDs throughout.
    R = [2,4,8,14]
    Z = [16,32,64,112]
    n = 128
    A = [[(j^i, int(i<2 and j%2), 0) for j in range(n)]
         if i in R+Z+[0,1] else [] for i in range(n)]
    if not any(word[:4]):
        shifts = R
        odd = R[0]
    else:
        shifts = R[:2]+Z[:1]+R[2:]+Z[1:]
        odd = Z[0]
    values = dict(zip(R+Z,word))
    v=0
    visited=set()
    for pos,i in enumerate(shifts):
        assert v//2 not in visited
        visited.add(v//2)
        w=v^i
        j=v if pos%2==0 else w
        A[i][j]=(j^i,1-values[i],int(i==odd))
        v=w
    assert v==0
    return A, R, Z, values


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    failed=deletions=0
    for word in product((0,1),repeat=8):
        A,R,Z,values=build_block(word)
        assert scan(A,values,{})[0] is not None
        failed+=1
        if not any(word[:4]) and any(word[4:]):
            continue  # all sixteen such assignments use the same root block
        trial={i:int(i<2) for i in R+Z+[0,1]}
        assert (scan(A,trial,{})[0] is not None)==(not any(word[:4]))
        for missing in R+Z:
            fixed={i:int(i==R[0]) for i in R+Z+[0,1] if i!=missing}
            assert scan(A,fixed,{})[0] is None
            deletions+=1
    assert failed==256 and deletions==241*8
    print("Order 32768, separation 1. Audited 241 distinct populated blocks of order 128.")
    print("Inconsistent choices on the eight special controls:",failed)
    print("Feasible block tests with one special control missing:",deletions)
    print("Unused blocks contain only zero parity labels. Block checks passed.")


if __name__=="__main__":
    main()
