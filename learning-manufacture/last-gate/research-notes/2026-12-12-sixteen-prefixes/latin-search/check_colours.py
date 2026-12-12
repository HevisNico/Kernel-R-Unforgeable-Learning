"""Finite checks for the colouring reduction. Use Python 3.10+ and assertions."""
from itertools import product,combinations
from colour_arrays import build, decode, extend, structure, verifies


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    guards = 0
    # Each guard has two Y and two Z coordinates. No equality is assumed.
    for x0,x1 in product((0,1), repeat=2):
        possible = False
        for word in product((0,1),repeat=8):
            valid = True
            for b in (0,1):
                u,v,w,z = word[4*b:4*b+4]
                if x0 != 1 and (u^w != 1 or v^z != 0):
                    valid = False
                if x1 != b and (u^z != 0 or v^w != 0):
                    valid = False
            possible |= valid
            guards += 1
        assert possible == (x0 == 1)
    print("Guard and endpoint settings checked:",guards)
    all_edges = list(combinations(range(3),2))
    assignments = completed = 0
    for flags in product((0,1),repeat=3):
        edges = [e for e,b in zip(all_edges,flags) if b]
        A,info = build(3,edges)
        structure(A,info)
        for colours in product(range(4),repeat=3):
            assignments += 1
            proper = all(colours[u] != colours[v] for u,v in edges)
            word = extend(info,colours)
            assert proper == (word is not None)
            if proper:
                assert verifies(A,word) and decode(info,word) == list(colours)
                completed += 1
        del A
    print("All 8 labelled graphs on three vertices:",assignments,"colourings,",completed,"verified full extensions")
    ratios=[]
    for t in (4,8,16):
        A,info = build(2,[(0,1)],t)
        structure(A,info)
        assert verifies(A,extend(info,[0,3]))
        ratios.append((info["n"],2*t,info["n"]//(2*t)))
        del A
    assert ratios==[(256,8,32),(512,16,32),(1024,32,32)]
    print("Padding (n, d, n/d):",ratios)
    # Exhaust only the projected constraints of K4 and K5, not full arrays.
    for r in (4,5):
        edge_list = list(combinations(range(r),2))
        count = 0
        for c in product(range(4),repeat=r):
            feasible = all(any(all(x==b or ((c[u]^c[v])>>b)&1
                                   for b in (0,1)) for x in (0,1))
                           for u,v in edge_list)
            assert feasible == (len(set(c)) == r)
            count += int(feasible)
        print("Projected K%d proper assignments:" % r,count)
    print("Colour checks passed.")


if __name__=="__main__":
    main()
