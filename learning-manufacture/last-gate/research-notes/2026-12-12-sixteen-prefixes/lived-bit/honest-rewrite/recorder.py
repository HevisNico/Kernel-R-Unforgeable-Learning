"""Append a passive coincidence recorder. Old ports alone define a valid rewrite."""
from network import build, compile_cnf, run, subsets, step
from itertools import product


def attach(instance, mark='1'):
    cells,data,h,k,x,y,bit = instance
    ext = cells.copy()
    # Cell zero is the mandatory guard, present in both network variants.
    assert cells[0] == ([('x','a'),('x','b'),('x','c')],1)
    ext.append(([('x','T'),('x',mark)],1))
    for j in range(2):
        ext.append(([('c',len(ext)-1),('c',0)],1))
    return ext


def test(read=step):
    count = 0
    for universal in [False,True]:
        for F in [[], [(1,)], [(-1,)], [(1,-2)], [(1,2,-1)], [(-1,-2,2)]]:
            n,edges = compile_cnf(2,F)
            I = build(n,edges,universal)
            c,d,h,k,x,y,bit = I
            ext = attach(I)
            start = run(ext,(0,)*(len(x)+6),h,read)
            assert start == x+(1,1,0,1,0,1)
            assert all(read(ext,start,L,2)[0] == start for L in h)
            for values in product([0,1],repeat=n):
                pos = {'T'} | {str(i if t else -i) for i,t in enumerate(values,1)}
                neg = set(d)-pos
                for path in [(pos,neg),(neg,pos)]:
                    a = read(ext,start,path[0],2)[0]
                    b = read(ext,a,path[1],2)[0]
                    assert a[:-6] == read(c,x,path[0],2)[0]
                    assert b[:-6] == read(c,a[:-6],path[1],2)[0]
                    assert b[-2] == 1-values[0]
                    if b[:-6] == y:
                        count += 1
                        assert all(read(ext,b,L,2)[0] == b for L in h)
    return count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    print('Successful instrumented paths checked in both orders:',test())
