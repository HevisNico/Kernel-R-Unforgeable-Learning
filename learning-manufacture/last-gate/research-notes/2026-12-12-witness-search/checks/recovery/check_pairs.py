"""Independent check of the PR 61 two-channel lemma and the proposed switch."""
from itertools import combinations
from check_forest import E, G, mul


def check_two_channels():
    # Retain exactly 59 binary coordinates in each channel. Precompute
    # the 57 x 57 arrays of alternating four-term sums at each separator.
    u=(1,2,0,3,4)
    U=[g for g in G if g not in (u,E)]
    code={g:1<<i for i,g in enumerate(x for x in G if x!=E)}
    code[E]=0
    table=[]
    for s in G:
        products=[[code[mul(mul(x,s),y)] for y in U] for x in U]
        table.append([products[i][j]^products[i][0]^products[0][j]^products[0][0]
                      for i in range(1,len(U)) for j in range(1,len(U))])
    count=0
    for A,B in combinations(table,2):
        piv=[0]*118
        rank=0
        for a,b in zip(A,B):
            c=a|(b<<59)
            while c:
                i=(c & -c).bit_length()-1
                if piv[i]:
                    c ^= piv[i]
                else:
                    piv[i]=c
                    rank+=1
                    break
            if rank==118:
                break
        assert rank==118
        count+=1
    assert count==1770
    print('PR 61 fixed switch: rank 118 on all 1,770 unordered separator pairs.')


def exchange(a,b):
    arr=bytearray(range(256))
    arr[a],arr[b]=b,a
    return bytes(arr)


def check_rho():
    # Label e and u by 0 and 1. Cyclic rotations cover all positions at once.
    tau=exchange(0,1)
    rho={}
    initial=bytes(range(60))
    for a,b in combinations(range(60),2):
        if (a,b)==(0,1):
            continue
        r=exchange(a,b)
        # Disjoint groups of four states for every shift of a fresh permutation.
        # At most 4 * previously used states are forbidden as a starting point.
        from itertools import permutations
        for tail in permutations(initial[-10:]):
            x=initial[:-10]+bytes(tail)
            z=x.translate(r)
            orbit=(x,z,x.translate(tau),z.translate(tau))
            # All formerly used groups are closed under cyclic shifts.
            if all(y not in rho for y in orbit):
                break
        else:
            raise AssertionError('No fresh orbit.')
        for i in range(60):
            a0,a1,a2,a3=(s[i:]+s[:i] for s in orbit)
            assert all(y not in rho for y in (a0,a1,a2,a3))
            rho.update({a0:a1,a1:a0,a2:a3,a3:a2})
    assert len(rho)==4*1769*60
    # All unmodified states retain tau. Fresh examples cover the 0 <-> 1 pair.
    possible=[set() for _ in range(60)]
    for s,t in rho.items():
        assert rho[t]==s and s.translate(tau) in rho
        diffs=[i for i in range(60) if s[i]!=t[i]]
        assert len(diffs)==2
        i,j=diffs
        assert (s[i],s[j])==(t[j],t[i])
        possible[i].add((s[i],t[i]))
        possible[j].add((s[j],t[j]))
    # Include the diagonal 0/1 cases realized by a swap outside {0,1}.
    for x in rho:
        if rho[x]==x.translate(exchange(2,3)):
            for i,a in enumerate(x):
                possible[i].add((a,rho[x][i]))
    fresh=initial[::-1]
    for i in range(60):
        s=fresh[i:]+fresh[:i]
        assert s not in rho and s.translate(tau) not in rho
        for j,(a,b) in enumerate(zip(s,s.translate(tau))):
            possible[j].add((a,b))
    assert all(len(p)==3600 for p in possible)
    print(f'Modified involution: {len(rho):,} exceptional states. '
          'Exactly two letters move. All 216,000 position and ordered-pair requests realized.')


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check_two_channels()
    check_rho()
