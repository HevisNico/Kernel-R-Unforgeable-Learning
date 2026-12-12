"""Optional comparison with a trusted local copy of PR 63 blocked-pairs/replay.py."""
from itertools import product
import importlib.util
from pathlib import Path
import sys
import hashlib
from interval import ordered, observe

EXPECTED = "693c67532fbdd826d6fed5d329b79baa94b270efb2b8c803d6e7111e167f4924"


def main(file):
    path=Path(file).resolve()
    if hashlib.sha256(path.read_bytes()).hexdigest()!=EXPECTED:
        raise ValueError("the supplied file differs from the checked PR 63 version")
    spec=importlib.util.spec_from_file_location("m2_reference",path)
    ref=importlib.util.module_from_spec(spec)
    sys.modules[spec.name]=ref
    spec.loader.exec_module(ref)
    runs,slots=0,0
    for b in range(2,11):
        for bits in product(range(2),repeat=b):
            schedule=list(ordered(bits))
            read,view=observe(schedule,b,diagnostics=True)
            for skip in (0,1):
                end,deltas=ref.run(schedule[skip:])
                assert end==frozenset(range(6*b))
                state=set()
                for t,delta in enumerate(deltas,skip):
                    state.update(delta)
                    v=view[t]
                    assert bool(delta)==v[1+skip]
                    if skip and t%4==1:
                        assert (6*(t//4)+1 in state)==read[t//4]
                    else:
                        assert tuple(sorted(state))==v[3*skip]
                    slots+=1
                runs+=1
    print("PR 63 reference matched.",runs,"runs and",slots,"attempted lessons.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    main(sys.argv[1])
