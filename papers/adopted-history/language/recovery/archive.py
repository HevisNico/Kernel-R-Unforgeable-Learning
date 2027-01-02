"""Audit saturation in the archived conversational sessions. Standard library."""
from pathlib import Path
from collections import Counter
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from relay import collect

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    records,_,_=collect()
    for r in (7,8):
        rows=[(x,f,z) for a,b,n,f,z,x in records if a==2 and n==r]
        assert len(rows)==16
        assert all(x==(100*z,)*3 for x,f,z in rows)
        counts=Counter((x,f) for x,f,z in rows)
        assert sorted(counts.values())==[4]*4
        best=sum(max(counts[x,f] for f in (0,1)) for x in {x for x,f,z in rows})
        assert best==8
        print("Trail copies",r,"score paths",len({x for x,f,z in rows}),
              "best possible report hits",best,"of",len(rows))
