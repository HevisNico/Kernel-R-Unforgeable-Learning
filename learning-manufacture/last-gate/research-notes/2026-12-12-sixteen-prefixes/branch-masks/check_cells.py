"""Compare violation indicators against the pinned Kernel R cell simulator."""
import sys
import ast
import hashlib
from pathlib import Path
from itertools import product
from damage import triangle_pair, joined


def read_model(path):
    # Execute only the reviewed simulator definitions from the pinned revision.
    data = Path(path).read_bytes().replace(b"\r\n", b"\n")
    if hashlib.sha256(data).hexdigest() != "8fbc513033f3a3aadda76ff11ea8dfc763910d16c7a0bfe3edaa2e137a7f472f":
        raise ValueError("Expected slack.py from the revision linked in damage.md")
    tree = ast.parse(data)
    tree.body = [n for n in tree.body if isinstance(n,ast.FunctionDef)
                 and n.name in {'build','step'}]
    ns = {}
    exec(compile(tree,str(path),'exec'),ns)
    return ns['build'],ns['step']


def compare_signals(F,m,build,step):
    cells=build(m,F)
    literals=[('x',i,s) for i in range(m) for s in (0,1)]
    X={(name,i):0 for name,ports,_ in cells for i in range(len(ports))}
    for les in [{'h',*literals},{'h','go',*literals}]*3:
        X,_=step(cells,X,les)
    cnt=[0,0]
    for x in product((0,1),repeat=m-1):
        for b in (0,1):
            ans=x+(b,)
            read={'go',*(('x',i,v) for i,v in enumerate(ans))}
            Y,_=step(cells,X,read)
            damage=[Y['c'+str(j),3] for j in range(len(F))]
            assert damage==[int(not any(ans[abs(l)-1]==(l>0) for l in c)) for c in F]
            cnt[b]+=int(not any(damage))
    print(2**m,"reads,",len(F),"clauses, solutions",cnt)
    return cnt


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    model=read_model(sys.argv[1])
    g=triangle_pair
    assert compare_signals(joined(g(1,2,3,4,5)+[(-1,-2)],[(-1,3)],6),6,*model)==[0,24]
    for flip in (0,1):
        F=joined(g(1,2,3,4,5,flip),g(6,2,4,3,5,1-flip),7)
        assert compare_signals(F,7,*model)==([0,6] if not flip else [6,0])
